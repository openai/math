module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.BasicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Certify
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Horizontal law via the day service
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}

open Lab PIT

variable [DayLaw]
variable {F G : Face} {m n : S.Records} {r : ℝ}

lemma Years.Incl.admission (h : x.Incl U p s F m n r) (c : Seal.Mode) :
    (x.stage U).Admission c F m F n r :=
  (h.src.choose_spec.sale c h.tgt.choose_spec h.aug).admit

lemma Depot.Gate.admission {c : Seal.Mode} (h : (bareDepot K c).Gate U x p s F G m) :
    (x.stage U).Admission c F m G m 1 :=
  ⟨h.src.choose_spec.sale c h.tgt.choose_spec (.self _ h.le h.slots), h.admits⟩

lemma Years.Grown.next_id [SealLaw] [BookLaw] (h : x.Grown U p s F m) (c : Seal.Mode) :
    x.next U c F m F m = 𝟙 _ := by
  have j := h.refl
  have a := j.admission c
  obtain ⟨d,h⟩ := h
  have : IsIso (x.next U c F m F m) := by
    apply h.incl_iso c h j.aug (Finset.Subset.refl d)
    obtain ⟨mem,max⟩ := (h.decks.valid.last_spec h.decks.nonempty).1
    exact ⟨_,mem,fun i m => (max i m).1⟩
  rw [← cancel_epi (x.next U c F m F m), Category.comp_id]
  exact a.comp a a.admits

theorem Years.Grown.bench [CanvasLaw] [CastLaw] (h : x.Grown U p s F m) (c : Seal.Mode) :
    (x.venue U c F m).P.Bench (F.light s) :=
  h.choose_spec.prod.valid.bench c

theorem bareBaseRules [CanvasLaw] [CastLaw] [BookLaw] (c : Seal.Mode) :
    (bareDepot K c).BaseRules U x p s where
  bench h := h.bench c
  incl h := by
    have v := (h.admission c).points.toPassport
    rw [Face.route_self] at v
    exact v
  enter h := h.admission.points.toPassport
  incl_comp h j := (h.admission c).comp (j.admission c) (j.admission c).admits
  incl_iso h d e := d.incl_iso c e h.aug
  enter_comp h j l := h.admission.comp j.admission l.admits
  enter_id h := h.next_id c
  comm g t h j :=
    ((h.admission c).comp t.admission t.admits).trans
      (g.admission.comp (j.admission c) t.admits).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
