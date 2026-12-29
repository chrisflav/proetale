import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import ProetaleBlueprint.Chapters.LocalStructure
import ProetaleBlueprint.Chapters.MoreOnLocalStructure
import ProetaleBlueprint.Chapters.RepleteCategories
import ProetaleBlueprint.Chapters.ProCategories
import ProetaleBlueprint.Chapters.Topology

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Pro-étale cohomology" =>

This blueprint tracks the formalisation of (pro-)étale cohomology in Lean,
following the paper *The pro-étale topology for schemes* by Bhatt and Scholze.
The formalisation covers the commutative-algebraic local structure (including
generalised Henselisations, w-contractible covers, and the weakly étale
factorisation theorem), replete categories, pro-sites, the comparison between
étale, continuous étale, and pro-étale cohomology (Bhatt–Scholze, Corollary
5.1.6 / Lemma 5.1.8 and Proposition 5.6.2), and the comparison of
$`\mathbb{Z}_\ell`-adic cohomology on the pro-étale site with the inverse limit
of mod-$`\ell^n` étale cohomology groups.

{include 0 ProetaleBlueprint.Chapters.LocalStructure}

{include 0 ProetaleBlueprint.Chapters.MoreOnLocalStructure}

{include 0 ProetaleBlueprint.Chapters.RepleteCategories}

{include 0 ProetaleBlueprint.Chapters.ProCategories}

{include 0 ProetaleBlueprint.Chapters.Topology}

{blueprint_graph}
{blueprint_summary}
