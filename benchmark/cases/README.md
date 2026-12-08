Put one folder per case here, and one `relations.json` beside them. `python benchmark/mutation_benchmark.py` then runs every case. A complete case is in `benchmark/example`. Run it with `python benchmark/mutation_benchmark.py benchmark/example results/example`.

`case.json` holds these entries.

| Entry | Content |
|---|---|
| `child`, `parent` | The mutated model and its parent, each with `objects`, `params`, `conditions`, `maps`, and `path`. Either can be the path of a saved model record. The parent needs only the `maps` that the child retains when `recovery` gives an expression |
| `recipient` | A name for the parent mechanism |
| `parameters`, `inputs` | The design point. A value is a number or an expression in `grid`, which runs from 0 to 1 |
| `axis`, `axis_unit` | The swept quantity, as an expression in the parameters and inputs, and its unit |
| `controls` | The fault sites: the map and field of the constitutive law, of the assembly balance, and of the response, the parameter `removed` that switches the added feature off, its `offset` for the recovery fault, and a `length` parameter for the unit fault |
| `binding` | A wrong expression for the response field |
| `feature_off` | Whether to add the control with the feature switched off |
| `recovery` | The response `field` and its `reference` without the feature: `parent`, or an expression |
| `concepts` | The quantity kind of each field, for the knowledge-graph check |

`checks.py` defines `independent(p, f, y)`. It receives the parameters, all computed fields, and the outputs. It returns the residuals of a calculation that does not use the maps, whether the target behavior holds, the response, and its unit. The names `np`, `relative`, `PHASE`, and `GAUSS` are available in it.

`relations.json` lists the pairs of quantity kinds that the knowledge graph links, each with `source` and `target`.
