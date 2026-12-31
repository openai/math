module
import OAI.NumberTheory.Langlands.Price.Compare
public import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic
public import OAI.NumberTheory.Langlands.Show
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-! # Transfer by matching -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG

variable {ι : Type} {L : Lab ι} (A : Scene L) (m : Seal.Mode)
variable {D E : DGCat.{0}} [Stable D] [Stable E]

/-- Respects all prices. -/
abbrev Runs (p : (ι → ℂ) → Price D.triCat) (r : ℝ) (F : (A.sec m).C ⟶ D) :=
  ∀ ⦃z⦄, z ∈ L.tube → F.Shows ((A.sec m).P.price z) (p z) r

variable {A m} {p : (ι → ℂ) → Price D.triCat} {g g' : A.seed.Rep D.Obj} {r s : ℝ}
  {F G : (A.sec m).C ⟶ D}

theorem Runs.base (h : A.Runs m p r F) (i : A.base.I) :
    F.Shows ((A.seal m).price i) (p i.1) r := by
  have t := h i.2
  rw [A.price_eq m i.2] at t
  exact t

theorem At.runs (h : A.At m p g r F) : A.Runs m p r F := h.shows

theorem At.of_iso (h : A.At m p g r F) (i : g ≅ g') : A.At m p g' r F :=
  ⟨⟨h.gen.some ≪≫ i⟩, h.shows⟩

theorem At.refl (A : Scene L) (m : Seal.Mode) :
    A.At m (A.sec m).P.price (A.gen m) 1 (𝟙 _) :=
  ⟨⟨(A.gen m).postIso (DMap.hId _)⟩, fun _ _ => .refl _⟩


theorem At.post (h : A.At m p g r F)
    {q : (ι → ℂ) → Price E.triCat} {f : D ⟶ E}
    (k : ∀ ⦃z⦄, z ∈ L.tube → f.Shows (p z) (q z) s) :
    A.At m q (g.post f.h) (r * s) (F ≫ f) :=
  ⟨⟨(A.gen m).postIso (F.hComp f) ≪≫ Graph.Rep.isoPost h.gen.some f.h⟩,
    fun _ hz => (h.shows hz).trans (k hz)⟩

namespace Ready

variable [SealLaw] (h : A.Ready)
include h

theorem see (m : Seal.Mode) : A.At m A.house.P.price A.eval 1 (A.see m) :=
  ⟨h.comp_see m, fun _ hz => DMap.shows_one.mpr ((h.display m hz).of_iso (DMap.hMk _).symm)⟩

variable (hp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
include hp

/-- Any given identification of restrictions lifts.
(Use `isoH` for an ordinary natural isomorphism.) -/
theorem iso (a : A.Runs m p r F) (b : A.Runs m p s G)
    (i : (A.gen m).post F.h ≅ (A.gen m).post G.h) :
    ∃ j : F.rep ≅ G.rep, ∀ v, atV j.hom ((A.gen m).obj v) = i.hom.app v := by
  let X : Diag A.seed.shape (A.sec m).C := (A.seal m).gen
  obtain ⟨α,hα⟩ := A.seed.full_iso (X := F.rep.comp X) (Y := G.rep.comp X)
    (Graph.Rep.isoAt i) (fun e => by
      rw [DGCat.Obj.comp_arm,DGCat.Obj.comp_arm]

      exact i.hom.naturality e)
  obtain ⟨j,hj⟩ := (h.spec m).iso (Q := fun z : A.base.I => p z.1) (fun z => hp z.2) a.base b.base α
  refine ⟨j,fun v => (atV_pre X j.hom v).symm.trans ?_⟩
  exact (congrArg (atV · v) hj).trans (hα v)

theorem unique (a : A.At m p g r F) (b : A.At m p g s G) : F = G := by
  obtain ⟨j,_⟩ := h.iso hp a.runs b.runs (a.gen.some ≪≫ b.gen.some.symm)
  exact (F.mk_rep).symm.trans ((DMap.mk_eq.mpr ⟨j⟩).trans G.mk_rep)

theorem go_eq (a : A.At m p g r F) : A.go m p g = F := by
  obtain ⟨_,k⟩ : ∃ s, A.At m p g s (A.go m p g) := Classical.epsilon_spec
    (show ∃ F, ∃ s, A.At m p g s F from ⟨F,r,a⟩)
  exact h.unique hp k a


/-- Pull an assignment across a display. -/
theorem lift {q : (ι → ℂ) → Price E.triCat} {d : D ⟶ E} {F : (A.sec m).C ⟶ E}
    (hq : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (q z))
    (hd : ∀ ⦃z⦄, z ∈ L.tube → d.Shows (p z) (q z) s)
    (hf : A.At m q (g.post d.h) (r * s) F) :
    A.At m p g r (A.go m p g) ∧ A.go m p g ≫ d = F := by
  have inh : Nonempty A.base.I := (tube_nonempty L).to_subtype
  have ready := Seal.ready_of_shows (m := m) inh
    (Q := fun i : A.base.I => p i.1) (R := fun i : A.base.I => q i.1)
    (fun i => hp i.2) (fun i => hq i.2) (fun i => hd i.2) hf.runs.base
  let X : Diag A.seed.shape (A.sec m).C := (A.seal m).gen
  have agree : Nonempty (d.rep.comp g.diag ≅ F.rep.comp X) := by
    rw [sketch_iso,d.rep.sketch_comp,g.sketch_diag,F.rep.sketch_comp]
    exact ⟨hf.gen.some.symm⟩
  obtain ⟨G,e,i⟩ := (h.spec m).lift ready agree
  have comp := DMap.mk_eq.mpr e
  rw [DMap.mk_comp,d.mk_rep,F.mk_rep] at comp
  have a : A.At m p g r (DMap.mk G) := by
    refine ⟨?_,fun _ hz => DMap.shows_of_trans (hd hz) (comp.symm ▸ hf.shows hz)⟩

    have j := (sketch_iso (X := G.comp X) (Y := g.diag)).mp i
    rw [G.sketch_comp,g.sketch_diag] at j
    exact ⟨(A.gen m).postIso (DMap.hMk G) ≪≫ j.some⟩
  rw [h.go_eq hp a]
  exact ⟨a,comp⟩

/-- Agreement implies transfer. -/
theorem transfer (a : A.Match m p g r) : A.At m p g r (A.go m p g) := by
  obtain ⟨E,_,q,f,d,s,hq,i,hf,hd⟩ := a
  have b := (h.see m).post hf
  rw [one_mul] at b
  exact (h.lift hp hq hd (b.of_iso i.some)).1


/-- A display into a section category realizing all generators has a section. -/
theorem split {f : D ⟶ (A.sec m).C}
    (hf : ∀ ⦃z⦄, z ∈ L.tube → f.Shows (p z) ((A.sec m).P.price z) r)
    (i : g.post f.h ≅ A.gen m) :
    A.At m p g r⁻¹ (A.go m p g) ∧ A.go m p g ≫ f = 𝟙 _ := by
  apply h.lift hp (fun _ hz => h.complete m hz) hf
  rw [inv_mul_cancel₀ (hf (tube_nonempty L).choose_spec).pos.ne']
  exact (At.refl ..).of_iso i.symm

omit hp in
/-- Criterion for equivalence: one set of generators maps to the other,
and the opposite assignment undoes it. -/
theorem iso_of_split {B : Scene L} (k : B.Ready) (e : DG.Graph.Map A.seed B.seed)
    {f : (A.sec m).C ⟶ (B.sec m).C}
    (a : A.At m (B.sec m).P.price ((B.gen m).pre e) r f)
    (g : B.seed.Rep (A.sec m).C.Obj)
    (i : g.post f.h ≅ B.gen m) (j : g.pre e ≅ A.gen m) :
    IsIso f := by
  obtain ⟨b,right⟩ := k.split (fun _ hz => h.complete m hz) a.shows i
  exact ⟨⟨_, h.unique (fun _ hz => h.complete m hz)
    ((a.post b.shows).of_iso (Graph.Rep.isoPre b.gen.some e ≪≫ j)) (.refl ..), right⟩⟩


end Ready
end OAI.NumberTheory.Langlands.LatticeModifications.Scene

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal.Mode

theorem finite_le (m) : finite ≤ m := ⟨fun h => False.elim h, fun h => False.elim h⟩

theorem le_full (m) : m ≤ full := ⟨fun _ => trivial, fun _ => trivial⟩

variable {C : TriCat.{0}} {P : Price C} {m n : Mode}

theorem Complete.mono (h : n.Complete P) (le : m ≤ n) : m.Complete P :=
  ⟨fun a => h.direct (le.1 a), fun a => h.inverse (le.2 a)⟩

theorem Complete.price (h : full.Complete P) : P.Complete := ⟨h.direct trivial,h.inverse trivial⟩

theorem complete (m : Mode) (h : P.Complete) : m.Complete P :=
  ⟨fun _ => h.directComplete, fun _ => h.inverseComplete⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Seal.Mode
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG

variable {ι : Type} {L : Lab ι} (A : Scene L)

/-- Mode increase arrow. -/
def grow (m n : Seal.Mode) : (A.sec m).C ⟶ (A.sec n).C :=
  A.go m (A.sec n).P.price (A.gen n)

namespace Ready

variable [SealLaw] {A} (h : A.Ready) {m n k : Seal.Mode}
include h

theorem grow (le : m ≤ n) :
    A.At m (A.sec n).P.price (A.gen n) 1 (A.grow m n) := by
  apply (h.lift (fun _ hz => (h.complete n hz).mono le) (fun _ hz => m.complete (h hz))
    (h.see n).shows (r := 1) (F := A.see m) ?_).1
  rw [one_mul]
  exact (h.see m).of_iso (h.see n).gen.some.symm


theorem restrict (le : m ≤ n)
    {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}
    {g : A.seed.Rep D.Obj} {r : ℝ} {f : (A.sec n).C ⟶ D}
    (a : A.At n p g r f) : A.At m p g r (A.grow m n ≫ f) := by
  simpa only [one_mul] using ((h.grow le).post a.shows).of_iso a.gen.some

theorem grow_self (m) : A.grow m m = 𝟙 _ :=
  h.go_eq (fun _ hz => h.complete m hz) (At.refl A m)

theorem grow_trans (le : m ≤ n) (te : n ≤ k) :
    A.grow m k = A.grow m n ≫ A.grow n k :=
  h.go_eq (fun _ hz => (h.complete k hz).mono (le.trans te)) (h.restrict le (h.grow te))

theorem grow_see (le : m ≤ n) : A.grow m n ≫ A.see n = A.see m :=
  h.unique (fun _ hz => m.complete (h hz)) (h.restrict le (h.see n)) (h.see m)

end Ready
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
