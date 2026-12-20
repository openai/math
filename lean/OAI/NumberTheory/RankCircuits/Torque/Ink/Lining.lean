/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Shot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}

namespace Ink

variable {p : HPrime}

attribute [local trop_trigger hintCast] hintCast_hnatCast


namespace Shot

private lemma count (h : Shot z s p) :
    ∃ n : ℕˢ, 0 < n ∧ pin.Mod n ∧
      s.mu/2 ≤ z.main.fare p (n * depth z s p : ℕˢ) ∧
      z.main.fare p (n * depth z s p : ℕˢ) ≤ s.mu := by
  have v : 0 < s.mu ∧ 1 ≼ₐ[gS.v] s.mu ∧ s.mu ≼ₐ[gS.v] 1 := by trop only [h.ready.1]
  simp only [z.main.fare_times]
  generalize hF : z.main.fare p (depth z s p) = F
  have b := h.bounds
  rw [hF] at b
  generalize s.mu = μ at *
  exact ⟨hnceil (μ/2/F), by xtrop +cash only [v,b]⟩



local notation "Cold" => z.main.X s
local notation "γ" => z.main.G.res pin.v
local notation "tar" => z.main.G.res (z.main.fare p (depth z s p))
local notation "heat" => lens z s p


variable (h : Shot z s p)
include h

local notation "endcap" => z.main.G.res gS.v

private lemma ticket {n : ℕˢ} (m : pin.Mod n)
    (l : s.mu/2 ≤ z.main.fare p (n * depth z s p : ℕˢ))
    (u : z.main.fare p (n * depth z s p : ℕˢ) ≤ s.mu) :
    1 ≼ₐ[endcap] z.main.G.res n * weight z s p := by

  have f : z.main.G.res n * tar =
      z.main.G.res (z.main.fare p (n * depth z s p : ℕˢ)) := by
    rw [Station.fare_times,Scale.res_mul (by trop only [m]) (by trop only [h.bounds])]
  have nm : z.main.G.res n ≼ₐ[γ] 1 := by rtrop only [m]
  have e := h.volume.mul_left nm
  rw [←mul_assoc, f] at e
  have a : 1 ≼ₐ[endcap] z.main.G.res (z.main.fare p (n * depth z s p : ℕˢ)) ∧
      1 ≼ₐ[endcap] z.main.G.res s.nu := by
    revert l u
    generalize z.main.fare p (n * depth z s p : ℕˢ) = F
    intro l u
    rtrop only [h.ready.1,l,u]
  have b : endcap ≼ γ := by rtrop only
  trop -triggers only [a,b,e]

variable [PlaceAPI] {X lo hi : (z.main.X s).Flag}

/-- Though a backing's travel assumption is shorter for the lo → hi leg,
the lost amplification only costs factors moderate at the backing precision. -/
theorem lining (b : Back z s X lo hi) :
    (heat hi).nd₁ (heat X) ≺ 1 := by
  have k := h.vault.room
  have pin2 : 2 ≤ γ := by rtrop only
  have cap : 2 ≤ endcap ∧ endcap ≤ γ := by rtrop only
  obtain ⟨n,pos,m,l,u⟩ := h.count
  let j := n * depth z s p
  have dn : 0 ≤ z.main.G.res n ∧ z.main.G.res n ≼ₐ[γ] 1 := by xrtrop +cash only [m]
  have sm : gS.Mod (z.main.fare p j) := by
    have hi : z.main.fare p j ≤ s.mu := u
    have lo : s.mu/2 ≤ z.main.fare p j := l
    revert lo hi
    generalize z.main.fare p j = F
    intro lo hi
    trop only [h.ready.1,lo,hi]
  have e := k.atDepth (i := j) (by trop only [sm])
  have ep : z.main.Room gS s p j :=
    ⟨by trop only,by trop only [h.ready.1],h.has,by trop only [h.large],sm,by rw [z.main_n]; trop⟩
  have tst (i : ℕˢ) (bound : i ≤ j) :
      Test z s true (z.main.ver s (z.main.powMat p i)) := by
    refine .inr ⟨p,i,(e.mono bound).mf,fun _ => le_trans ?_ (show z.main.fare p j ≤ _ from u),rfl⟩
    xtrop +cash only [bound]

  have w := k.windup X lo hi pos m e
    (fun i le => by rtrop only [b.travels _ (tst i le).full])
    (fun i le => by rtrop only [b.lower _ (tst i le)])
  change _ * ((heat X).tr - (heat hi).tr) ≤ₐ[γ] z.main.burr s p j * _ at w
  have lost : X.over lo ≺ₐ[endcap] 1 := by
    rtrop only [X.over_nonneg lo, X.over_le_d₁ lo, X.d₁_comm lo, b.close]
  have ov : (heat hi).over (heat X) ≺ₐ[γ] 1 := by
    have c := b.upper _ (.inl rfl)
    rw [Flag.leak_id] at c
    have d : hi.over X ≺ₐ[γ] 1 := by rtrop only [c]
    have g := k.burr_over hi X
    change (heat hi).over (heat X) ≤ _ at g
    trop -triggers only [d,g,k.burr_mod,(heat hi).over_nonneg (heat X)]
  rw [Flag.nd₁_eq]
  change (heat hi).d₁ (heat X) / weight z s p ≺ 1
  have eq : (heat hi).d₁ (heat X) =
      2*(heat hi).over (heat X) + ((heat X).tr - (heat hi).tr) := by
    rw [Flag.d₁,Flag.over_eq,Flag.over_eq,sup_comm]; ring
  xtrop -triggers only [dn,w,pin2,cap,ep.burr_mod,lost,ov,eq,h.ticket m l u,
    (heat hi).d₁_nonneg (heat X),weight_pos z s p]
