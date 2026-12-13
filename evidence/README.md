# Evidence from the clean verification

No redactions were necessary. All three files are byte-identical to the original records. They contain no absolute local paths. The relative link in the review is preserved.

* [summary.json](summary.json) records the clean build, completion order, frozen core digest and axiom list.
* [combined.txt](20261213T022449776740Z-fresh/builds/probe0/combined.txt) is the original type and axiom output for the final theorem and three supporting results.
* [final_fidelity.md](final_fidelity.md) records the separate statement and non-circularity review.

The original run invoked Lean directly with the dependency packages of the pinned Lake project. The archive contains the 1,439 original source files. The toolchain selector, Lake file and Lake manifest are copied byte for byte from that dependency project and were checked against two clean copies. The archived run did not save separate copies of these three configuration files. The original Lake default target belongs to the dependency project. The explicit build below the main README heading compiles the proof in the recorded topological order.
