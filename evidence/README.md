# Checking the minimum of 55

[Paper](../reading/manuscript.pdf) · [Commands and expected results](REPRODUCE.md) · [Claim index](evidence.json) · [Sources](SOURCES.md)

## Two ways into the proof

**Start with a real pair.** On [page 17](../reading/manuscript.pdf#page=17), put row 0 on the first input and transpose row 8 on the second. The example gives the 23 triples. Count the different outputs that are not input units. Each of those sixteen outputs must first appear at a gate. Sharing intermediate sums cannot lower that count. [Page 45](../reading/manuscript.pdf#page=45) gives a witness for every successful placement.

**Start with a hypothetical counterexample.** Follow one short leg from [Lemma 3.4](../reading/manuscript.pdf#page=8) through [§4.2](../reading/manuscript.pdf#page=11). The other two legs have no price restriction in this argument. This is the part to audit if you are worried about a missing family. Check the domains before comparing solutions, including empty cases.

## What each calculation contributes

| Claim | Inputs and checks | Limit |
|---|---|---|
| 55 suffices | [upper.py](upper.py) evaluates both integer programs, all 729 coefficients of each, the printed gates and the signed summand correspondence. | The programs give an upper bound. |
| (S) Every short leg belongs to the 32 rows | The [primary plan](proof55/src/plan.py) builds the questions and reconstructs the roster. [Alternate domains](proof55/src/cover_check.py), [opposite input order](proof55/src/opposite.cpp) and [bit restoration](proof55/src/second_bits.cpp) check different stages. | The reduction from an arbitrary formula to these cases uses the paper’s geometric lemmas and cited inequalities. |
| (M) Compatible short legs force the third list | [force.py](proof55/src/force.py) checks two rounds of local consistency. [match.py](proof55/src/match.py) pairs occurrences and solves the output equations by a different method. | Both start with the short rows. Neither establishes (S). |
| Transfer to the integer minimum | [Cited55.lean](proof55/formal/Cited55.lean) and [Optimal.lean](proof55/formal/Optimal.lean) give the formal implication. [entry/](entry/) handles a separate wire argument. | Lean takes the numerical premises, (S) and (M) as inputs. |

The matching algorithms first recover the triples. Only then does the code compare them with the supplied [long rows](proof55/certificates/long-rows.json) and [recorded placements](proof55/certificates/matches.tsv). The eight printed row indices include a duplicate at 0 and 3. The theorem requires coverage and sixteen distinct nonunit forms on every row. It does not require an optimal XOR schedule for the third list.

## Finding a calculation

The [machine-readable index](evidence.json) uses the LaTeX labels of 25 claims. Look up `calc:match`, for example. The record gives the page, prerequisite claims, exact evidence digests and check names. The `checks` table gives commands to run from this directory. [index_check.py](index_check.py) checks the links to the supplied sources and the [167 cited statement addresses](source-locators.tsv). The paper explains why the calculations suffice.

For a first run from the repository root use `python3.15 -B -IS evidence/quick.py`. [The replay guide](REPRODUCE.md) gives the two longer routes and the exact boundary of each check.
