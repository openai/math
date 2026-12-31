module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge.Carry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching

/-!
# Patch
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open CategoryTheory.Langlands

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [TensorExact N]
variable {P : Palette N} {w w' : Ctx Noise} {X Y : N}

namespace Badge

variable (B : Badge P) (S : Scene P) {m : Machine P}

abbrev dot (X Y : N) (w : Ctx Noise) (i : w.pos) :
    ((Ctx.leaf X).pair (.leaf Y)).Emb (line X Y w) :=
  (Ctx.Emb.refl _).pair (.leaf (cells Y w) i)

abbrev edge (X Y : N) (w : Ctx Noise) {i j : w.pos} (h : i ≠ j) :
    ((Ctx.leaf Y).pair (.leaf Y)).Emb (line X Y w) :=
  ((Ctx.Emb.leaf (cells Y w) i).join (.leaf (cells Y w) j) (fun _ _ => h)).trans (.inr ..)

abbrev patch (matchup : Matching w) (f : w.pos ↪ m.A.pos) :=
  B.overlay S m w.shape f matchup.swap

def spot (w : Ctx Noise) {i j : w.pos} (h : i ≠ j) (a : m.A.pos) :=
  put (dot m.amb B.coin w i) (B.solo m a) ⊓ put (edge m.amb B.coin w h) B.stitch

lemma patch_eq (p : Matching w) (f : w.pos ↪ m.A.pos) :
    B.patch S p f =
      (S.rel m).tensor ⊤ ⊓ Finset.univ.inf (fun i => B.spot w (p.swap_ne i).symm (f i)) := by
  apply congrArg (fun x => _ ⊓ x)
  apply Finset.inf_congr rfl
  intro i _
  rw [dite_eq_left (p.swap_ne i).symm]
  rfl

lemma along_spot (e : w.Emb w') {i j : w.pos} (h : i ≠ j) (a : m.A.pos) :
    put (along _ _ e) (B.spot w h a) = B.spot w' (e.injective.ne h) a := by
  rw [spot,spot,put_inf, ← put_trans, ← put_trans]
  congr 2
  · exact Ctx.Emb.ext (by rintro (_|_) <;> rfl)
  · exact Ctx.Emb.ext (by rintro (_|_) <;> rfl)

lemma along_tensor (e : w.Emb w') (x : Sb X) :
    put (along X Y e) (x.tensor ⊤) = x.tensor ⊤ := by
  erw [← put_inl (.leaf X) (cells Y w), ← put_inl (.leaf X) (cells Y w'), ← put_trans]
  congr 1

lemma along_patch (e : w.Emb w') (p : Matching w) (f : w.pos ↪ m.A.pos) :
    put (along _ _ e) (B.patch S p f) = (S.rel m).tensor ⊤ ⊓
      Finset.univ.inf (fun i => B.spot w' (e.injective.ne (p.swap_ne i).symm) (f i)) := by
  rw [patch_eq, put_inf, along_tensor, put_infs]
  simp_rw [along_spot]

lemma patch_unit (f : (Ctx.one (α := Noise)).pos ↪ m.A.pos) :
    B.patch S .unit f = (S.rel m).tensor ⊤ := by
  rw [patch_eq, Finset.univ_eq_empty, Finset.inf_empty, inf_top_eq]

lemma patch_join (p : Matching w) (q : Matching w') (f : (w.pair w').pos ↪ m.A.pos) :
    B.patch S (p.join q) f =
      wing (B.patch S p (.trans .inl f)) ⊤ ⊓
        (_ ◁ₐ (tBraid ..).hom).push (wing (B.patch S q (.trans .inr f)) ⊤) := by
  erw [← along_inl _ _ w w', ← along_inr _ _ w w',
    along_patch, along_patch, patch_eq, ← inf_inf_distrib_left]
  congr 1
  apply eq_of_forall_le_iff
  intro
  simp only [le_inf_iff, Finset.le_inf_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩,
    fun h i => by cases i; exact h.1 _; exact h.2 _⟩

lemma patch_iso (p : Matching w) (e : w.Iso w') (f : w'.pos ↪ m.A.pos) :
    B.patch S (p.reindex e) f =
      (_ ◁ₐ (e.coh (fun _ => B.coin)).hom).push (B.patch S p (e.equiv.toEmbedding.trans f)) := by
  erw [← along_iso, along_patch, patch_eq]
  congr 1
  apply eq_of_forall_le_iff
  intro
  simp only [Finset.le_inf_iff, Finset.mem_univ, true_implies]
  rw [← e.equiv.forall_congr_right]
  refine forall_congr' fun i => iff_of_eq ?_
  congr 2
  simp [Matching.swap_reindex]

abbrev twins (x y : Noise) := (Ctx.leaf x).pair (.leaf y)

/-- Double passive condition. -/
def knot := B.stitch ⊓ (tBraid ..).hom.push B.stitch

open Ctx.Iso

lemma edge_left (X Y : N) (x y : Noise) (a) :
    put (edge X Y (twins x y) (i := .inl ()) (j := .inr ()) (by simp)) a =
      Sb.tensor ⊤ a := by
  have e : edge X Y (twins x y) (i := .inl ()) (j := .inr ()) (by simp) =
      (relabelPair (.leaf x) (.leaf y) (fun _ => Y)).emb.trans (.inr ..) :=
    Ctx.Emb.ext (by rintro (_|_) <;> rfl)
  rw [e, put_trans, put_inr, put_iso, coh_relabelPair,IsoA.refl_hom,Mor.aid_push]

lemma edge_right (X Y : N) (x y : Noise) (a) :
    put (edge X Y (twins x y) (i := .inr ()) (j := .inl ()) (by simp)) a =
      Sb.tensor ⊤ ((tBraid ..).hom.push a) := by
  have e : edge X Y (twins x y) (i := .inr ()) (j := .inl ()) (by simp) =
      (braid ..).emb.trans (edge X Y (twins x y) (i := .inl ()) (j := .inr ()) (by simp)) :=
    Ctx.Emb.ext (by rintro (_|_) <;> rfl)
  rw [e, put_trans, edge_left, put_iso, coh_braid]

lemma patch_pair (x y : Noise) (f : (twins x y).pos ↪ m.A.pos) :
    B.patch S (.pair x y) f =
      (S.rel m).tensor B.knot ⊓
        (wing (B.solo m (f (.inl ()))) ⊤ ⊓
          (_ ◁ₐ (tBraid ..).hom).push (wing (B.solo m (f (.inr ()))) ⊤)) := by
  have eq : (Finset.univ : Finset (twins x y).pos) = {.inl (), .inr ()} := by
    ext i; cases i <;> simp
  have l : dot m.amb B.coin (twins x y) (.inl ()) =
      along _ _ (.inl (.leaf x) (.leaf y)) := Ctx.Emb.ext (by rintro (_|_) <;> rfl)
  have r : dot m.amb B.coin (twins x y) (.inr ()) =
      along _ _ (.inr (.leaf x) (.leaf y)) := Ctx.Emb.ext (by rintro (_|_) <;> rfl)
  rw [patch_eq, eq, Finset.inf_insert, Finset.inf_singleton, spot, spot]
  erw [l,r,edge_left,edge_right,along_inl,along_inr]
  rw [Sb.tensor_eq_inf _ B.knot,knot,(tLeft_exact _).sub_inf,
    ← Sb.tensor_top, ← Sb.top_tensor, ← Sb.top_tensor]
  have h {α : Type} [SemilatticeInf α] (a b c d e : α) :
      a ⊓ (b ⊓ c ⊓ (d ⊓ e)) = (a ⊓ (c ⊓ e)) ⊓ (b ⊓ d) := by ac_rfl
  exact h ..

end Badge
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
