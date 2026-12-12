module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Code
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Representation of a code

A Torsor presents a Code if it has an equivariant coordinate on
local points, transforming by the cocycle.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G : AGp S} {X Y : SFT S}
variable {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} {s' : S.pt R'}

namespace Code

structure Rep (c : G.Code X) (T : G.Torsor X) where
  t : G.Cochain T.E
  sec : t.d = c.pull T.p
  act {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : T.E.pt s) (g : G.pt s) :
    t.val (T.act y g) = t.val y + g

namespace Rep

attribute [simp] sec act

variable {c : G.Code X} {T : G.Torsor X}
    (r : c.Rep T)

lemma move (φ : R →+* R') (h : s.map φ = s') (y : T.E.pt s) :
    r.t.val (transferPt T.E φ h y) = c.val φ h (T.p.pt y) + G.map φ h (r.t.val y) :=
  (r.t.d_eq _).mp r.sec φ h y

lemma diff (y z : T.E.pt s) (e : T.p.pt y = T.p.pt z) :
    T.diff y z e = r.t.val z - r.t.val y := by
  rw [eq_sub_iff_add_eq, add_comm, ← r.act, T.act_diff]

lemma ext_pt {y z : T.E.pt s} (hx : T.p.pt y = T.p.pt z) (ht : r.t.val y = r.t.val z) :
    y = z :=
  (T.diff_eq_zero hx).mp (by rw [r.diff, ht, sub_self])

lemma exists_pt (x : X.pt s) (g : G.pt s) :
    ∃ y : T.E.pt s, T.p.pt y = x ∧ r.t.val y = g := by
  obtain ⟨y,rfl⟩ := T.surj x
  exact ⟨T.act y (g - r.t.val y), by simp⟩

def pt (x : X.pt s) (g : G.pt s) : T.E.pt s := (r.exists_pt x g).choose

@[simp] lemma p_pt (x : X.pt s) (g : G.pt s) : T.p.pt (r.pt x g) = x :=
  (r.exists_pt x g).choose_spec.1

@[simp] lemma t_pt (x : X.pt s) (g : G.pt s) : r.t.val (r.pt x g) = g :=
  (r.exists_pt x g).choose_spec.2

@[simp] lemma pt_eta (y : T.E.pt s) : r.pt (T.p.pt y) (r.t.val y) = y :=
  r.ext_pt (by simp) (by simp)

@[simp] lemma act_pt (x : X.pt s) (a b : G.pt s) :
    T.act (r.pt x a) b = r.pt x (a+b) :=
  r.ext_pt (by simp) (by simp)

lemma transfer_pt (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) (a : G.pt s) :
    transferPt T.E φ h (r.pt x a) =
      r.pt (transferPt X φ h x) (c.val φ h x + G.map φ h a) :=
  r.ext_pt (by simp) (by rw [r.move, p_pt, t_pt, t_pt])

lemma section_pull (f : Y ⟶ T.E) {g : Y ⟶ X} (h : f ≫ T.p = g) :
    (r.t.pull f).d = c.pull g := by simp [Code.pull_comp,h]

include r in
lemma split_pull (f : Y ⟶ T.E) {g : Y ⟶ X} (h : f ≫ T.p = g) :
    (c.pull g).Split :=
  ⟨_,r.section_pull f h⟩

lemma ext_hom {f g : Y ⟶ T.E} (h : f ≫ T.p = g ≫ T.p)
    (h' : r.t.pull f = r.t.pull g) : f = g :=
  SFT.Hom.ext_local_pt _ _ (fun x => r.ext_pt (by rw [← SFT.pt_comp,h,SFT.pt_comp])
    (by rw [← Cochain.pull_val,h',Cochain.pull_val]))

variable [IsLocallyNoetherian S]

include r

lemma zlt : c.ZLT := by
  intro x
  obtain ⟨U,hx,f,hf⟩ := T.exists_section x
  exact ⟨U,hx,r.split_pull f hf⟩

lemma exists_lift (g : Y ⟶ X) {b : G.Cochain Y} (h : b.d = c.pull g) :
    ∃ f : Y ⟶ T.E, f ≫ T.p = g ∧ r.t.pull f = b := by
  obtain ⟨f,hf⟩ := SFT.exists_hom_of_localPt
    (fun x => r.pt (g.pt x) (b.val x)) (by
      intro R R' _ _ _ _ s x φ
      rw [← transferPt_rfl, ← transferPt_rfl, transfer_pt, b.move, h,
        pull_val, pt_transferPt])
  exact ⟨f, SFT.Hom.ext_local_pt _ _ (by intros; rw [SFT.pt_comp,hf,p_pt]),
    Cochain.ext (by intros; rw [Cochain.pull_val,hf,t_pt])⟩

lemma exists_lift_pt (g : Y ⟶ X) {b : G.Cochain Y} (h : b.d = c.pull g) :
    ∃ f : Y ⟶ T.E, ∀ {R : Type} [CommRing R] [IsLocalRing R]
      {s : S.pt R} (x : Y.pt s), f.pt x = r.pt (g.pt x) (b.val x) := by
  obtain ⟨f,hf,hb⟩ := r.exists_lift g h
  exact ⟨f, fun x => by rw [← hf, ← hb, SFT.pt_comp,Cochain.pull_val,pt_eta]⟩

end Rep

end Code

namespace Torsor

variable (T : G.Torsor X)

lemma exists_code : ∃ c : G.Code X, Nonempty (c.Rep T) := by
  choose j hj using @T.surj
  let t : G.Cochain T.E := ⟨fun y => T.diff (j (T.p.pt y)) y (hj _)⟩
  have act {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : T.E.pt s) (g : G.pt s) :
      t.val (T.act y g) = t.val y + g := by
    simp [t]
  have fact {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') {y z : T.E.pt s}
      (e : T.p.pt y = T.p.pt z) :
      t.d.val φ h y = t.d.val φ h z := by
    obtain ⟨g,rfl⟩ := T.transitive e
    rw [Cochain.d_val, Cochain.d_val, transfer_act, act, act, map_add]; abel
  refine ⟨⟨fun φ h x => t.d.val φ h (j x), ?_⟩, ⟨⟨t,Code.ext ?_, @act⟩⟩⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ φ h ψ k x
    rw [t.d.cocycle φ h ψ k]
    exact congrArg (· + _) (fact ψ k (by simp [hj]))
  · intro _ _ _ _ _ _ _ _ φ h y
    exact fact φ h (hj _).symm

end Torsor

end OAI.NumberTheory.Transcendence.AGp
