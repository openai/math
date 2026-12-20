/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Venue
public import OAI.NumberTheory.RankCircuits.SQ.ND
public import OAI.NumberTheory.RankCircuits.Assembly.Nudge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

structure Dark (g : Scale) (X Y : V.Flag) : Prop where
  fwd : Hears g X (Hom.id V) Y
  rev : Hears g Y (Hom.id V) X

namespace Dark
variable {X Y Z T : V.Flag}

@[refl] lemma refl (X : V.Flag) : Dark g X X := ⟨.order le_rfl,.order le_rfl⟩

@[symm] lemma symm (h : Dark g X Y) : Dark g Y X := ⟨h.rev,h.fwd⟩

lemma trans (h : Dark g X Y) (k : Dark g Y Z) : Dark g X Z :=
  ⟨by simpa using h.fwd.trans k.fwd, by simpa using k.rev.trans h.rev⟩

instance : Trans (Dark g) (Dark g) (Dark g (V := V)) := ⟨trans⟩

variable (h : Dark g X Y)
include h

lemma weak {f} (l : f ≤ g) : Dark f X Y := ⟨h.fwd.weaken l,h.rev.weaken l⟩

lemma sup (k : Dark g Z T) : Dark g (X ⊔ Z) (Y ⊔ T) := ⟨h.fwd.sup k.fwd,h.rev.sup k.rev⟩
lemma inf (k : Dark g Z T) : Dark g (X ⊓ Z) (Y ⊓ T) := ⟨h.fwd.inf k.fwd,h.rev.inf k.rev⟩
lemma add (k : Dark g Z T) : Dark g (X + Z) (Y + T) := ⟨h.fwd.add k.fwd,h.rev.add k.rev⟩


lemma seg (k : Dark g Z T) (a) : Dark g (X.seg Z a) (Y.seg T a) :=
  ⟨h.fwd.seg k.fwd a,h.rev.seg k.rev a⟩

lemma shift (a ma) : Dark g (X.shift a ma) (Y.shift a ma) := ⟨h.fwd.shift a ma,h.rev.shift a ma⟩

lemma scale {a ma} (m : g.Mod a) : Dark g (X.scale a ma) (Y.scale a ma) :=
  ⟨h.fwd.scale m,h.rev.scale m⟩

lemma smul (u : V.Aut) : Dark g (u • X) (u • Y) :=
  ⟨h.fwd.smul (by simp),h.rev.smul (by simp)⟩

lemma left {f : V ⟶ₕ W} {Z : W.Flag} (k : Hears g Y f Z) : Hears g X f Z := by
  simpa using h.fwd.trans k

lemma right {f : W ⟶ₕ V} {Z : W.Flag} (k : Hears g Z f Y) : Hears g Z f X := by
  simpa using k.trans h.rev

omit h in
lemma iff_d₁ : Dark g X Y ↔ g.Tiny (X.d₁ Y) := by
  suffices (Hears g X (Hom.id V) Y ∧ Hears g Y (Hom.id V) X) ↔ g.Tiny (X.d₁ Y) by
    rw [← this]; exact ⟨fun h => ⟨h.fwd,h.rev⟩,fun h => ⟨h.1,h.2⟩⟩
  unfold Hears
  rw [Flag.leak_id,Flag.leak_id,Flag.d₁]
  rtrop only [X.over_nonneg Y,Y.over_nonneg X]


lemma nd₁ (v : Room g V) : g.Tiny (X.nd₁ Y) := by
  rw [Flag.nd₁_eq,v.unit_eq]
  rtrop only [iff_d₁.mp h,v.lower,v.small]

lemma nd (v : Room g V) (x : X.Fits g) (y : Y.Fits g) : g.Tiny (X.nd Y) :=
  (x.tiny_nd_iff y).mpr (h.nd₁ v)


omit h

lemma nudged {a} (b : X.Nudged Y a) (tiny : g.Tiny a)
    (m : g.Mod V.dim) : Dark g X Y :=
  iff_d₁.mpr (by rtrop [b.d₁,X.d₁_nonneg Y])

lemma of_tr (p : Hears g X (Hom.id V) Y) (e : g.Tiny (X.tr - Y.tr : G.R)) :
    Dark g X Y := by
  refine ⟨p,?_⟩
  unfold Hears at *
  rw [Flag.leak_id,Flag.over_eq] at p ⊢
  rw [sup_comm]
  rtrop only [p,e]

lemma of_smul (u : V.Aut) (p : Hears g X u.hom X) : Dark g (u • X) X := by
  apply of_tr
  · unfold Hears at *
    rw [Flag.leak_id,Flag.smul_eq,← Iso.leak_eq_over]
    exact p
  · rw [Flag.smul_eq,Iso.tr_move]; rtrop only

end Dark
end OAI.NumberTheory.RankCircuits.Collision
