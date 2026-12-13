import CandidatePolynomial
import SmallAllExcluded
import RayRowAtlas

/-- The frozen graph threshold equals the unique zero of the explicit
    integer polynomial in CandidatePolynomial in the interval
    (6929077063/10000000000, 6929077064/10000000000). -/
theorem criticalConnectivity_eq :
    KuramotoCore.criticalConnectivity = KuramotoCore.S7Explicit.mu0 :=
  KuramotoCore.Round12.SmallArc.critical_eq_of_twelve
    KuramotoCore.Round12.SmallArc.all_excluded
    KuramotoCore.Round12.Rays.covers_atlas

#print axioms criticalConnectivity_eq
#print axioms KuramotoCore.S7Explicit.mu0_polynomial
#print axioms KuramotoCore.S7Explicit.mu0_unique_root
