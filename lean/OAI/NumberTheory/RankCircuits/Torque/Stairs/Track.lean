/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Ramp
public import OAI.NumberTheory.RankCircuits.Flags.Via

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Stairs

open NSA Growth ScaleSeq HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj}
variable {tail : ℝˢ → V.Sub} {side : ℝˢ → W.Sub} {P : V.Flag} {Q : W.Flag}

lemma Follows.through (h : Follows tail P) (k : Follows side Q)
    (R : V.Sub → W.Sub → Prop)
    (l : R ⊤ ⊤) (r : R ⊥ ⊥)
    (m : ∀ x, StairFrac x → R (tail x) (side x))
    (t) : R (P.cut t) (Q.cut t) := by
  rcases (grid G).cases t with g|g|⟨i,g⟩
  · rwa [h.on.low g,k.on.low g]
  · rwa [h.on.high g,k.on.high g]
  · rw [h.cell g,k.cell g]
    exact m _ (part i)

lemma Follows.all (h : Follows tail P)
    (R : V.Sub → Prop) (l : R ⊤) (r : R ⊥)
    (m : ∀ x, StairFrac x → R (tail x))
    (t) : R (P.cut t) :=
  h.through h (fun a _ => R a) l r m t

variable {U : C.Obj} {wing : ℝˢ → U.Sub} {B : U.Flag}

lemma Follows.via (h : Follows tail P) (k : Follows wing B)
    {f : Hom V U}
    (e : ∀ r, StairFrac r → f.image (tail r) ≤ wing r) : P.Via f B :=
  h.through k (fun a b => f.image a ≤ b) le_top (by simp) e

lemma ker_le {f : Hom V U} {Z : C.Obj} {g : Hom U Z} {k : Hom V Z}
    (e : g.comp f = k) : f.ker ≤ k.ker := by
  intro _ x hx
  rw [Hom.mem_ker, ←e, Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]

lemma move_ker {f : Hom V U} {Z A : C.Obj} {g : Hom Z A} {k : Hom V Z} {v : Hom U A}
    (e : g.comp k = v.comp f) : k.image f.ker ≤ g.ker := by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rw [Hom.mem_ker, ← Hom.comp_apply,e,Hom.comp_apply,Hom.mem_ker.mp hy,Hom.apply_zero]

lemma ker_dim {f : Hom V U} (e : f.Surjective) : f.ker.dim = V.dim - U.dim := by
  rw [eq_sub_iff_add_eq]
  simpa [e.range] using f.dim_ker_add_range

end OAI.NumberTheory.RankCircuits.Stairs
