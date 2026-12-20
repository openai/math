/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj} {p q : X ⟶ₕ X}
variable {s : Obs G} {x : X.El s} {U : X.Sub}

/-- A projector, predicate form. -/
def Projector (p : X ⟶ₕ X) : Prop := p.comp p = p

namespace Projector

theorem twice (h : p.Projector) (x : X.El s) : p (p x) = p x := by simpa using Hom.congr h x

theorem mem_range (h : p.Projector) : x ∈ₕ p.range ↔ p x = x := by
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨y,rfl⟩; exact h.twice y, fun e => ⟨_,e⟩⟩

theorem fixed (h : p.Projector) (hx : x ∈ₕ p.image U) : p x = x :=
  h.mem_range.mp (p.image_le_range U hx)

theorem inf_range (h : p.Projector) (U : X.Sub) : U ⊓ p.range ≤ p.image U := by
  intro s x hx; obtain ⟨hx,e⟩ := Obj.Sub.mem_inf.mp hx
  exact Hom.mem_image.mpr ⟨_,hx,h.mem_range.mp e⟩

theorem inf_image (h : p.Projector) (U : X.Sub) : U ⊓ p.image U = U ⊓ p.range :=
  le_antisymm (inf_le_inf_left U (p.image_le_range U)) (le_inf inf_le_left (h.inf_range U))

theorem image_of_le (h : p.Projector) (hu : U ≤ p.range) : p.image U = U := by
  apply le_antisymm
  · intro s x hx; obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
    rwa [h.mem_range.mp (hu hy)]
  · exact le_trans (le_inf le_rfl hu) (h.inf_range U)

theorem compl (h : p.Projector) : (id X - p).Projector := by
  unfold Projector; ext; simp [h.twice]

theorem range_compl (h : p.Projector) : (id X - p).range = p.ker := by
  ext
  simp [h.compl.mem_range]

theorem ker_compl (h : p.Projector) : (id X - p).ker = p.range := by
  ext
  simp [h.mem_range, sub_eq_zero,eq_comm]

theorem leak (h : p.Projector) (U : X.Sub) : (p.image U).leak U =
    (p.image U).dim + ((id X - p).image U).dim - U.dim := by
  rw [Obj.Sub.leak, inf_comm, h.inf_image, ← h.ker_compl]
  rw [← (id X - p).dim_inf_ker_add_image U]
  abel

theorem le_sup_compl (_ : p.Projector) (U : X.Sub) :
    U ≤ p.image U ⊔ (id X - p).image U := by
  intro s x hx
  exact Obj.Sub.mem_sup.mpr ⟨_, p.mem_image_of_mem hx, _, (id X - p).mem_image_of_mem hx, by simp⟩

theorem inf_compl (h : p.Projector) (U V : X.Sub) :
    p.image U ⊓ (id X - p).image V = ⊥ := by
  apply bot_unique
  intro s x hx
  obtain ⟨hx,hy⟩ := Obj.Sub.mem_inf.mp hx
  have g := (id X - p).image_le_range V hy
  rw [h.range_compl, Hom.mem_ker] at g
  exact Obj.Sub.mem_bot.mpr ((h.fixed hx).symm.trans g)

end Projector
end OAI.NumberTheory.RankCircuits.HX.Hom
