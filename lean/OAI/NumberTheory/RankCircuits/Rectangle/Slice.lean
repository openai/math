/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.EllipticRank.QBar.Flat
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard
public import OAI.NumberTheory.RankCircuits.Rectangle.Film
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
variable {plain : Bool} (z : Plates plain) [SectionPage z]

theorem free_V₂_mass {p x} (hp : z.Has p) (hx : z.Width x) :
    (z.V₂ x p).Free (2*z.B) (z.unit * z.G.res x) := by
  rw [← z.dim_V_mass hx]; exact z.free_V₂_dim hp _

theorem free_Vy_mass {p x} (hp : z.Has p) (hx : z.Width x) :
    (z.Vy x p).Free z.B (z.unit * z.G.res x) := by
  rw [← z.dim_V_mass hx]; exact z.free_Vy_dim hp _

variable {p : HPrime} (hp : z.Has p)
include hp

theorem vy_crop {x y A} (h : z.Pass x y A) :
    z.vy p x y A = (z.vy₂ p x y A).crop (z.B/2) z.B := by
  obtain ⟨_,e⟩ := z.slice_vy hp h
  refine Hom.crop_ext _ _ (fun a => ?_)
  rw [Hom.crop_proj]
  simpa only [Hom.comp_apply] using! Hom.congr e.symm a

theorem vy_one {x} (hx : z.Width x) : z.vy p x x 1 = Hom.id _ := by
  rw [z.vy_crop hp hx.diag, z.vy₂_one hp hx, Hom.crop_id]
  rfl

theorem vy_mul {x y w A B} (h : z.Pass y w A) (j : z.Pass x y B) :
    z.vy p x w (A*B) = (z.vy p y w A).comp (z.vy p x y B) := by
  rw [z.vy_crop hp (h.mul j), z.vy_crop hp h, z.vy_crop hp j, z.vy₂_mul hp h j, Hom.crop_comp]

theorem vy_add {x y A B} (h : z.Pass x y A) (j : z.Pass x y B) :
    z.vy p x y (A+B) = z.vy p x y A + z.vy p x y B := by
  rw [z.vy_crop hp (h.add j), z.vy_crop hp h, z.vy_crop hp j, z.vy₂_add hp h j, Hom.crop_add]

theorem vy_neg {x y A} (h : z.Pass x y A) :
    z.vy p x y (-A) = -z.vy p x y A := by
  rw [z.vy_crop hp h.neg, z.vy_crop hp h, z.vy₂_neg hp h, Hom.crop_neg]

theorem vy_zero {x y} (h : z.Pass x y 0) : z.vy p x y 0 = 0 := by
  rw [z.vy_crop hp h, z.vy₂_zero hp h, Hom.crop_zero]

omit hp in
theorem vx_nat_inj {x y} {m : ℕˢ} (hx : z.Width x) (hy : z.Width y) (pos : 0 < m)
    (h : x + z.logSize m ≤ₐ[z.sharp.v] y) :
    (z.vx x y (z.natMat m)).Injective := by
  have nn : 0 ≤ z.logSize m := (z.ht_nonneg _).trans (z.ht_natMat m)
  have i : z.Width (z.logSize m) := by trop
  have j : z.Width (z.logSize m+x) := by trop
  have k := z.vx_radix i hx j pos (by trop) (by trop)
  have a := j.pass hy (by trop)
  have b : z.Pass x (z.logSize m+x) (z.natMat m) :=
    ⟨hx,j,z.ok_natMat m,by trop⟩
  have e : 1 * (z.natMat m) = z.natMat m := by
    zstd z
    classical
    exact Matrix.one_mul _
  rw [← e, z.vx_mul a b]
  refine (z.vx_inc_inj a).comp ?_
  intro s u v eq
  have := k.1 (x := HX.Obj.El.pair 0 u) (x' := HX.Obj.El.pair 0 v) (by simp [eq])
  simpa using congrArg HX.Obj.El.snd this

theorem vy₂_inj {x y A} (h : z.Pass x y A) (hx : (z.vx x y A).Injective) :
    (z.vy₂ p x y A).Injective := by
  have i : (z.v x).whereIn (z.track A) z.den ≤ z.den := by
    intro _ a ha
    obtain ⟨u,v⟩ := Zone.mem_whereIn.mp ha
    apply (Obj.view_eq_zero (X := z.V x) (h := u)).mp
    apply hx
    rw [z.vx_view h, Hom.apply_zero, Obj.view_eq_zero]
    exact v
  have j := z.Q.red_mono p i
  rw [z.Q.red_whereIn (z.ht_v x) z.ht_den _ hp] at j
  rw [show z.Q.red p z.den = z.den₂ p from z.red_den p] at j
  rw [Hom.injective_iff]
  intro a
  induction a using Obj.El.ind
  rw [z.vy₂_view hp h,Obj.view_eq_zero,Obj.view_eq_zero]
  exact fun e => j (Zone.mem_whereIn.mpr ⟨‹_›,e⟩)

theorem vy_inj {x y A} (h : z.Pass x y A) (hx : (z.vx x y A).Injective) :
    (z.vy p x y A).Injective := by
  rw [z.vy_crop hp h]
  exact (z.vy₂_inj hp h hx).crop _ _ (z.free_V₂_dim hp _) (z.free_V₂_dim hp _)

end Plates
end OAI.NumberTheory.RankCircuits.Square
