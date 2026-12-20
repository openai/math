/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Winding

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


namespace HX.Obj.Flag

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag}

lemma Fits.over_moderate (x : X.Fits g) (y : Y.Fits g) (hg : g ≤ G)
    (m : g.Mod V.dim) : g.Mod (X.over Y) := by
  obtain ⟨a,_,b⟩ := x
  obtain ⟨c,_,d⟩ := y
  rtrop [X.over_nonneg Y,
    (b.mono (le_max_left a c)).over_le_dim (d.mono (le_max_right a c))]

lemma leak_sup_shared (f : V ⟶ₕ V) :
    (X ⊔ Y).leak f (X ⊔ Y) ≤ X.leak f X + Y.leak f Y := by
  layer t
  rw [cut_sup,f.image_sup]
  exact Sub.leak_sup_le ..

end HX.Obj.Flag


namespace Square.Station

variable {z : Station} {s : Slot} {g : Scale} {p : HPrime} {i j : ℕˢ}

local notation "γ" => z.G.res g.v
local notation "tar(" i ")" => z.G.res (z.fare p (i : ℕˢ))
local notation "v(" i ")" => z.ver s (z.powMat p (i : ℕˢ))
local notation "en(" i ")" => z.engrave s p i
attribute [local trop_trigger hintCast] hintCast_hnatCast


lemma fare_times (z : Station) (p : HPrime) (n i : ℕˢ) :
    z.fare p (n*i : ℕˢ) = n * z.fare p i := by unfold Params.fare; push_cast; ring

private lemma amplify {G : Scale} {A B C : G.R} (hg : g ≤ G) (mod : g.Mod C)
    (h : ∀ n : ℕˢ, 0 < n → g.Mod n →
      G.res n * A ≤ₐ[G.res g.v] G.res n * B + C) :
    A ≤ₐ[G.res g.v] B := by

  by_contra e
  let d := (|C|+1)/(A-B)
  have d0 : 0 < d := by unfold d; trop
  have m : g.Mod d := by unfold d; rtrop
  obtain ⟨n,l,u⟩ : ∃ n : ℕˢ, (d : ℝˢ) < n ∧ (n : ℝˢ) ≤ d.val + 1 := by
    have dn : 0 ≤ d.val := by rtrop
    generalize d.val = x at dn ⊢
    standardize with dn
    refine ⟨⌊x⌋₊+1, ?_⟩
    push_cast; exact ⟨Nat.lt_floor_add_one x, by linarith [Nat.floor_le dn]⟩
  have b := h n (by xrtrop +cash) (by rtrop)
  have : d ≤ G.res n := by rtrop
  unfold d at this
  rw [div_le_iff₀ (show 0 < A-B from by trop),mul_sub] at this
  trop only [b,this]
namespace Room

variable {X Y : (z.X s).Flag}

/-- Sharp engraving coefficient. Travel means all accessible forwards winds
preserve each endpoint at integrated leakage precision. -/
lemma wind_over (h : z.Room g s p i)
    (moderate : g.Mod (X.over Y))
    (x : ∀ j : ℕˢ, g.Mod (z.fare p j) → X.leak (v(j)) X ≺ₐ[γ] 1)
    (y : ∀ j : ℕˢ, g.Mod (z.fare p j) → Y.leak (v(j)) Y ≺ₐ[γ] 1) :
    (en(i) X).over (en(i) Y) ≤ₐ[γ]
      (tar(i) * z.G.res s.a⁻¹) * X.over Y := by
  have mono : Monotone (en(i)) := by
    intro A B le t
    rw [z.cut_engrave s i h.hp,z.cut_engrave s i h.hp]
    exact z.etch_mono s i h.hp (le t)
  have o : (en(i) X).over (en(i) Y) ≤ (en(i) (X ⊔ Y)).tr - (en(i) Y).tr := by
    rw [Flag.over_eq]
    exact tsub_le_tsub_right (Flag.tr_mono (sup_le (mono le_sup_left) (mono le_sup_right))) _
  have sharp : (en(i) (X ⊔ Y)).tr - (en(i) Y).tr ≤ₐ[γ]
      (tar(i) * z.G.res s.a⁻¹) * X.over Y := by
    refine amplify (C := z.G.res (s.t*p.log) * z.G.res s.a⁻¹ * X.over Y)
      (by trop) (by rtrop) ?_
    intro n pos m
    have e := h.atDepth (i := n*i) (by rw [fare_times]; trop)

    have w := h.windup (X ⊔ Y) Y Y pos m e
      (by
        intro j le
        have a := (e.mono le).mf
        trop only [(X ⊔ Y).leak_nonneg (v(j)) (X ⊔ Y),
          Flag.leak_sup_shared (X := X) (Y := Y) (v(j)),
          x j a, y j a])
      (fun j le => y j (e.mono le).mf)
    unfold burr at w
    rw [fare_times, Scale.res_mul (by trop) (by trop),
      Flag.over_eq,sup_assoc,sup_idem,←Flag.over_eq] at w
    convert w using 1
    ring
  trop only [o,sharp]
