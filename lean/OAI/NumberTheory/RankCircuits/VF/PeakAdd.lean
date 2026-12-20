/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Pressure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

open scoped HX.Sizes

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
variable [C.Compact]
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} (a : W.Bundle X X') (b : W.Bundle Y Y')

variable {Z : C.Obj} {Z' : HPrime → H.Obj}

/-- Pressure respects grading along f, through g. -/
def Duct (g : Scale) (A : X.Flag) (B : Y.Flag) (c w : G.R) (f : X ⟶ₕ Y) : Prop :=
  ∀ U V, a.pressure A c w U + b.pressure B c w V ≤ₐ[G.res g.v]
    a.pressure A c w (f.stop U V) + b.pressure B c w (f.pass U V)

theorem duct [W.Graded] {A : X.Flag} {B : Y.Flag} {c : G.R} (w : G.R)
    {f : X ⟶ₕ Y}
    (gh : g ≤ t.h) (c0 : 0 ≤ c) (cm : g.Mod c.val)
    (fits : A.Fits g) (fits' : B.Fits g)
    (land : ∀ u, g.Tiny ((f.image (A.cut u)).leak (B.cut u)).val)
    (pole : (a.pole b f).val ≤ₐ[g.v] 0) : a.Duct b g A B c w f := by
  intro U V
  have leak : A.leak f B =ₐ[G.res g.v] (0 : G.R) := by
    layer u
    by_cases m : g.Mod u
    · right; constructor
      · rtrop only [land u,gh]
      · rtrop only [m,gh]
    · left
      rw [fits.far m,fits'.far m,Flag.cut_zero,Flag.cut_zero]
      split <;> simp
  have p : a.pole b f ≤ₐ[G.res g.v] (0 : G.R) := by rtrop only [gh,pole]
  have gg : G.res g.v ≼ₐ[G.res t.h.v] 1 := by rtrop only [gh]
  have cs : c ≼ₐ[G.res g.v] 1 := by rtrop only [gh,cm]
  trop only [a.pressure_grade b A c w B f U V c0,leak,p,gg,cs]

theorem peak_add (d : W.Bundle Z Z') (A : X.Flag) (B : Y.Flag) (D : Z.Flag)
    (c w : G.R) (i : X ⟶ₕ Z) (j : Y ⟶ₕ Z)
    (h : (i.copair j).Bijective)
    (m : X.dim + Y.dim = Z.dim)
    (hi : a.Duct d g A D c w i)
    (hj : b.Duct d g B D c w j)
    (top : a.pressure A c w ⊤ + b.pressure B c w ⊤ =ₐ[G.res g.v]
      d.pressure D c w ⊤) :
    a.peak A c w + b.peak B c w =ₐ[G.res g.v] d.peak D c w := by
  have full (S) : i.pass ⊤ (j.pass ⊤ S) = ⊤ := by
    apply top_unique
    intro s z _
    obtain ⟨q,eq⟩ := h.2 z
    rw [Hom.copair_apply] at eq
    refine Obj.Sub.mem_sup.mpr ⟨_,Hom.mem_image.mpr ⟨q.fst, by simp,rfl⟩,_,?_,eq⟩
    exact (show j.image ⊤ ≤ j.pass ⊤ S from le_sup_left)
      (Hom.mem_image.mpr ⟨q.snd, by simp,rfl⟩)

  apply AlmostLE.antisymm
  · have no : i.stop ⊤ (j.pass ⊤ ⊥) = ⊥ ∧ j.stop ⊤ ⊥ = ⊥ := by
      have p := i.dim_stop_pass ⊤ (j.pass ⊤ ⊥)
      have q := j.dim_stop_pass ⊤ ⊥
      rw [full,Obj.Sub.dim_top,Obj.Sub.dim_top] at p
      rw [Obj.Sub.dim_top,Obj.Sub.dim_bot] at q
      rw [← Obj.Sub.dim_eq_zero,← Obj.Sub.dim_eq_zero]
      constructor <;> cash only [p,q,m]
    obtain ⟨U,u⟩ := a.peak_attain A c w
    obtain ⟨V,v⟩ := b.peak_attain B c w
    have hj := hj V ⊥
    have hi := hi U (j.pass V ⊥)
    rw [show j.stop V ⊥ = ⊥ from bot_unique ((j.stop_mono le_top le_rfl).trans no.2.le),
      pressure_bot,pressure_bot] at hj
    rw [show i.stop U (j.pass V ⊥) = ⊥ from bot_unique
      ((i.stop_mono le_top (j.pass_mono le_top le_rfl)).trans no.1.le),
      pressure_bot] at hi
    trop only [u,v,hi,hj,d.pressure_le D c w (i.pass U (j.pass V ⊥))]
  · obtain ⟨S,s⟩ := d.peak_attain D c w
    have hi := hi ⊤ (j.pass ⊤ S)
    rw [full] at hi
    trop only [s,top,hi,hj ⊤ S,a.pressure_le A c w (i.stop ⊤ (j.pass ⊤ S)),
      b.pressure_le B c w (j.stop ⊤ S)]

end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
