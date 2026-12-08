<img alt="New and transferred maps join two compositions into a mutation, and Lean accepts it" width="80%" src="../figures/mutation.gif">

A mutation edits the maps or the connections of an accepted composition. Green maps are kept from a parent, gold maps are new, and pale yellow maps come from a donor. The three operators are those of Fig. 3a of the paper.

| Operator | Diagram | Change |
|---|---|---|
| Addition | <img alt="Addition" width="220" src="../figures/addition.png"> | A new branch runs beside a kept map, and an assembly map joins their outputs |
| Substitution | <img alt="Substitution" width="220" src="../figures/substitution.png"> | A map is replaced at fixed domain and codomain |
| Crossover | <img alt="Crossover" width="220" src="../figures/crossover.png"> | A connected part of a donor composition moves into the recipient through entry and exit maps |

A mutation request goes through the same loop as a composition, with the accepted parents attached to the goal. Source review and Lean decide whether the candidate is accepted.

```python
import json
from pathlib import Path
from formalgen.supervisor import supervise

goal = request + "\nAccepted parent compositions\n" + json.dumps(parents)
result = supervise(client, papers, goal, Path("results/mutation"))
```

`request` states the change and the response that it should establish. `parents` are records of the [registry](../examples/registry.json). `papers` are the PDFs of the parents and of any added law.

| Call | Use |
|---|---|
| `discovery.check_diagram_edit(parent, candidate, edit, donor)` | Check the map connections, and compare the retained equations and domains with the parents |
| `discovery.apply_edit(parent, edit, replacement, objects, params, conditions)` | Replace a path segment of a parent with new maps |
| `discovery.compare_outputs(values, pairs)` | Differences and ratios between selected outputs at fixed inputs |

The [Discovery notebook](../Discovery.ipynb) holds the request cell and compares the two fiber states of the worked example.
