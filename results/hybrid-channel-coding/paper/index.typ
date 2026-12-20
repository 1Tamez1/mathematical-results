#import "style.typ": *

== Formal verification

For the positive-noise converse one can follow the ordered-tuple argument through a decomposition into prisms, or follow the cubical argument using parity on boxes directly. They share target-grid operations. Neither needs a code construction. Conversely the upper bound uses no overlap theorem. At zero noise compactness gives the all-points tail. The single-fiber theorem gives a second route.

The program #raw("Foundation.lean") starts with an empty kernel environment and rechecks the entire proof closure, including library dependencies. The only axioms used are #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound"). The order estimates leave the best leading constants open. The file DECLARATIONS.md in the repository lists the declaration for each result.
