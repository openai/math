module

public import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget

/-! # Spreading out existence of commutative group structure -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

namespace AGp

variable {S : Scheme.{0}}

open SFT

/-- Equational presentation of a commutative group. -/
structure Laws {X : SFT S} (e : base S ⟶ X) (a : X.prod X ⟶ X) (n : X ⟶ X) : Prop where
  unit : pair (X.toBase ≫ e) (𝟙 X) ≫ a = 𝟙 X
  neg : pair n (𝟙 X) ≫ a = X.toBase ≫ e
  comm : pair (fst X X) (snd X X) ≫ a = pair (snd X X) (fst X X) ≫ a
  assoc : pair (fst _ X ≫ a) (snd _ X) ≫ a =
    pair (fst _ X ≫ fst X X) (pair (fst _ X ≫ snd X X) (snd _ X) ≫ a) ≫ a

lemma laws (G : AGp S) : Laws G.zeroHom G.addHom G.negHom := by
  constructor
  all_goals
    apply run_ext
    intros
    rw [run, run]
    simp
  all_goals
    simp only [symm_rawEquiv_pt, run_addHom, add_assoc]
  exact add_comm ..


namespace Laws

variable {X : SFT S} {e : base S ⟶ X} {a : X.prod X ⟶ X} {n : X ⟶ X}
variable (h : Laws e a n) {R : Type} [CommRing R] (s : S.pt R)

include h

lemma commPt (x y : X.pt s) : a.pt (pairPt x y) = a.pt (pairPt y x) := by
  simpa using congrArg (fun f => SFT.Hom.pt f (pairPt x y)) h.comm

lemma unitPt (x : X.pt s) : a.pt (pairPt (e.pt (basePt s)) x) = x := by
  simpa [basePt_unique (X.toBase.pt x)] using
    congrArg (fun f => SFT.Hom.pt f x) h.unit

@[implicit_reducible] def grp : AddCommGroup (X.pt s) :=
  letI : Zero (X.pt s) := ⟨e.pt (basePt s)⟩
  letI : Add (X.pt s) := ⟨fun x y => a.pt (pairPt x y)⟩
  letI : Neg (X.pt s) := ⟨n.pt⟩
  {
    add_assoc x y z := by
      simpa using! congrArg (fun f => SFT.Hom.pt f (pairPt (pairPt x y) z)) h.assoc
    zero_add := h.unitPt s
    add_zero x := (h.commPt s ..).trans (h.unitPt s x)
    neg_add_cancel x := by
      simpa [basePt_unique (X.toBase.pt x)] using!
        congrArg (fun f => SFT.Hom.pt f x) h.neg
    add_comm := h.commPt s
    nsmul := nsmulRec
    zsmul := zsmulRec
  }

def obj : AGp S where
  alg := X
  grp := h.grp
  naturality φ hφ x y := by
    subst hφ
    change (a.pt (pairPt x y)).map φ = a.pt (pairPt (x.map φ) (y.map φ))
    rw [← SFT.Hom.pt_map, map_pairPt]

end Laws

def ExistsGroup (X : SFT S) : Prop := ∃ G : AGp S, G.alg = X

theorem existsGroup_iff (X : SFT S) :
    ExistsGroup X ↔ ∃ e : base S ⟶ X, ∃ a n, Laws e a n := by
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨_, _, _, laws G⟩
  · rintro ⟨_, _, _, h⟩
    exact ⟨h.obj, rfl⟩

end AGp

namespace Spread.Unif
open Filter

variable {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
  {S : Tower (WithTop I)} [S.Good] {X : ∀ i : Scope c, SFT (S.obj i.idx)}
  (U : Unif S X)

theorem laws {e : ∀ i, SFT.base _ ⟶ X i}
    {a : ∀ i, (X i).prod (X i) ⟶ X i} {n : ∀ i, X i ⟶ X i}
    (he : (base S c).Hom U e) (ha : (U.prod U).Hom U a) (hn : U.Hom U n)
    (h : AGp.Laws (e ⊤) (a ⊤) (n ⊤)) :
    ∀ᶠ i in stages (Scope c), AGp.Laws (e i) (a i) (n i) := by
  have z := U.hom_toBase.comp he
  have p := U.hom_fst U
  have q := U.hom_snd U
  have r := (U.prod U).hom_fst U
  have s := (U.prod U).hom_snd U
  filter_upwards [
    ((z.pair U.hom_id).comp ha).eq U.hom_id h.unit,
    ((hn.pair U.hom_id).comp ha).eq z h.neg,
    ((p.pair q).comp ha).eq ((q.pair p).comp ha) h.comm,
    (((r.comp ha).pair s).comp ha).eq
      (((r.comp p).pair (((r.comp q).pair s).comp ha)).comp ha) h.assoc]
    with i h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩

include U in
theorem spreadAGp (g : AGp.ExistsGroup (X ⊤)) :
    From c fun d hcd => ∀ i : Scope d, AGp.ExistsGroup (X (i.up hcd)) := by
  obtain ⟨e, a, n, h⟩ := (AGp.existsGroup_iff _).mp g
  apply (From.and ((base S c).spread_hom U e)
    (From.and ((U.prod U).spread_hom U a) (U.spread_hom U n))).bind
  rintro d hcd ⟨⟨e', he⟩, ⟨a', ha⟩, ⟨n', hn⟩⟩
  refine ((U.res hcd).laws he ha hn h).from_scope.mono ?_
  intro b hdb hb i
  exact (AGp.existsGroup_iff _).mpr ⟨_, _, _, hb i⟩

end Spread.Unif

end OAI.NumberTheory.Transcendence
