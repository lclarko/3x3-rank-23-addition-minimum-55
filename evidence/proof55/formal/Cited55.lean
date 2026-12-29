import Checks
import Optimal
/- Project the cited RR theorem statements to the numerical argument used here.
   The external statements remain parameters. No sorry or numerical axiom is introduced. -/
namespace Price55
open Mission53
theorem by_citation (external : Cited.Projected) (s : SingleCoverage) (m : MatchingCoverage) :
    Run.Minimum 55 :=
  optimal (Cited.source_iff.mp external) s m

theorem via_twelve (external : Cited.Twelve) (s : SingleCoverage) (m : MatchingCoverage) :
    Run.Minimum 55 :=
  optimal (Cited.from_twelve external) s m

end Price55
#check Price55.by_citation
#check Price55.via_twelve
#print axioms Price55.by_citation
#print axioms Price55.via_twelve
