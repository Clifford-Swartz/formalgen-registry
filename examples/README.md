The example follows the paper. A sunflower phototropism model and a bamboo radial grading model are composed, and their mutation is the [sunflower and bamboo laminate](sunflower_bamboo/README.md). The notebooks regenerate its proof obligations before evaluating the equations and testing the predictions.

| Composition | Physical response | Evidence |
|---|---|---|
| Delayed phototropic bending of an unloaded planar rod | Fixed light through delayed auxin transport, growth, rod equilibrium and shared tip feedback | [Diagram](compositions/plant_phototropism/composition.png) · [Proof](compositions/plant_phototropism/certificate.lean) · [Source scope](compositions/plant_phototropism/provenance.json) |
| Bamboo radial grading and bending stiffness | C1 radial modulus profile to exact moments, matched rigidity and static stiffness | [Diagram](compositions/bamboo_radial_gradient/composition.png) · [Proof](compositions/bamboo_radial_gradient/certificate.lean) · [Radial proof](compositions/bamboo_radial_gradient/static_supplement/radial_certificate.lean) |

The [registry](registry.json) holds the mathematical records of both compositions.
