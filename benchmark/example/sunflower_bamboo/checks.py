"""Wall modulus from a rotation of the lamina stiffness, and bending rigidity from a radial integral of the modulus."""


def rotated(Q, c, s):
    """Lamina stiffness in the wall axes for a fiber direction with cosine c and sine s."""
    T = np.array([[c*c, s*s, 2*c*s], [s*s, c*c, -2*c*s], [-c*s, c*s, c*c - s*s]])
    R = np.diag([1., 1., 2.])        # engineering shear strain
    return np.linalg.inv(T) @ Q @ R @ T @ np.linalg.inv(R)


def independent(p, f, y):
    Q = np.array([[p['Q11'], p['Q12'], 0], [p['Q12'], p['Q22'], 0], [0, 0, p['Q66']]])
    M = p['E_m']/(1 - p['nu_m']**2)*np.array([[1, p['nu_m']], [p['nu_m'], 1]])
    r_i, r_w, r_o, E_i = p['r_i'], p['r_w'], p['r_o'], p['E_m']
    g, w = GAUSS
    residuals = {}
    for end in 'DA':
        c, s = float(np.max(f['c_' + end])), float(np.max(f['s_' + end]))
        ply = (rotated(Q, c, s) + rotated(Q, c, -s))/2        # balanced pair of plies
        A11, A12, A22 = (M[i, j] + p['V_o']*(ply[i, j] - M[i, j]) for i, j in [(0, 0), (0, 1), (1, 1)])
        E_o = A11 - A12**2/A22                                # no hoop force in the wall
        # The modulus rises quadratically from the inner to the outer surface, with a smooth joint at r_w.
        q_i, q_o = (E_o - E_i)/((r_w - r_i)*(r_o - r_i)), (E_o - E_i)/((r_o - r_w)*(r_o - r_i))
        B = 0.
        for lo, hi, E in [(r_i, r_w, lambda r: E_i + q_i*(r - r_i)**2), (r_w, r_o, lambda r: E_o - q_o*(r_o - r)**2)]:
            for node, weight in zip(g, w):
                r = (lo + hi)/2 + (hi - lo)*node/2
                B = B + np.pi*weight*(hi - lo)/2*E(r)*r**3
        residuals['wall_modulus_' + end] = relative(f['E_o_' + end], E_o, np.max(np.abs(E_o)))
        residuals['bending_rigidity_' + end] = relative(y['B_g_' + end], B, np.max(np.abs(B)))
    return residuals, bool(np.all(y['B_g_A'] > y['B_g_D'])), y['B_g_A'], 'N*m**2'
