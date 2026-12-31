module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Hail
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Slit
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom

/-!
# Common cash and moving speed

Compare the preliminary earned kernels of speed variants. We write the
image identity normalized to isolate *all* dependence on speed to the
link term; the paid light, dial, icon, etc. unchanged. Then use the
monotonicity result which needs just one rich variant.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Filter _root_.Topology Mandate PIT LongBridge Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}
variable [Serre.Available.{0}]

variable {j : ℚ} {x : Qty} {a : Batch M.N} {k : ℝ} {Ω : Worth.Mask S}

private lemma image_drive (r : Cab M P) (j : ℚ) (x : Qty)
    (g : ((vault r).ports a).Good r.U) (m : Worth.Mask S) (w) :
    let v := Clerk.pick r.wheel r.lamp x a
    let l := Clerk.filmCut (s := P.s) r.wheel (dial r) r.screen v.a
    (lamp r.U r.lamp).sub (pre (r.drive w) j x a m) =
      g.sq.push (v.icon.push ((dial r).get (Pane.slit (l 0)
        (fun i t => l (0 + Worth.link (P.drive w).s (m ⊓ m) i t)) j r.W))) :=
  (chest (r.drive w) m x a).K0_image g j m

private lemma pre_mono [ReceiptAPI] {r : Cab M P} {c : CurtainFor r}
    (h : Rich r c) (wx : Admitted r j x a k) {w₁ w₂}
    (le : w₁ ≤ w₂) (m) :
    pre (r.drive w₁) j x a m ≤ pre (r.drive w₂) j x a m := by
  let := h.ci
  have g := ((ReceiptAPI.league h j).ray wx).good
  refine (light_sat r.U (bulbs r.lamp)).faithful.sub_le_sub.mp ?_
  refine (image_drive r j x g m w₁).le.trans
    (le_trans (g.sq.push_mono (Mor.push_mono _ ((dial r).get_mono ?_)))
      (image_drive r j x g m w₂).ge)
  refine Pane.Reach.le_slit.mpr fun t ht =>
    (Pane.Reach.slit_le _ _ _ _ ht).trans (sup_le_sup ?_ le_rfl)
  obtain ⟨Ω,hm,pos⟩ := exists_around m
  simpa only [driveShot, inf_eq_right.mpr hm, inf_idem] using ReceiptAPI.mono h pos wx le m t ht

namespace GoodCab

variable {r : Cab M P} {c : CurtainFor r} (h : GoodCab r c)
include h

lemma often :
    ∃ᶠ w in 𝓝 P.s.w, Rich (r.drive w) c ∧ w ≤ P.s.w := by
  obtain ⟨w, tend, lt, rat⟩ := rat_ascenders P.s.w
  apply frequently_iff_seq_frequently.mpr
  exact ⟨w, tend, ((tend.eventually h.2).mono fun n e =>
    ⟨e (rat n), fun i => (lt n i).le⟩).frequently⟩

lemma fair : Fair r c := by
  obtain ⟨_, H, _⟩ := h.often.exists
  exact ⟨H.toGlass, H.ci, H.full, fun z => H.fits z⟩

lemma admit (wx : Admitted r j x a k) :
    ∀ᶠ w in 𝓝 P.s.w, Admitted (r.drive w) j x a k :=
  (wx.1.nearby h.1).mono fun _ w => ⟨w, wx.2⟩

variable [ReceiptAPI]

lemma ray (wx : Admitted r j x a k) : Ray h.fair.toGlass (vault r) a := by
  obtain ⟨_, ⟨H,_⟩, w⟩ := (h.often.and_eventually (h.admit wx)).exists
  exact (ReceiptAPI.league H j).ray w

lemma pre_le (wx : Admitted r j x a k) {w₁ w₂} (le : w₁ ≤ w₂) :
    pre (r.drive w₁) j x a ≤ pre (r.drive w₂) j x a := by
  obtain ⟨_, ⟨H,_⟩, w⟩ := (h.often.and_eventually (h.admit wx)).exists
  exact pre_mono H w le

/- Obtain the local assembly and effective revenue at the actual speed.
As in `Quest.Ticket`: uses just coupon and speed-invariant facts.
In particular does not require deep read or naturality at this speed. -/

variable [Strike]

lemma localRevenue (wx : Admitted r j x a k) (pos : 0 < Worth.mass Ω Ω) :
    LocalRevenue Ω (pre r j x a) (income r j x k) ((chest r Ω x a).beta Ω j) := by
  have tk := ReceiptAPI.coupon h.1 h.2 pos wx
  obtain ⟨b, o, v, E⟩ := tk.view
  refine ⟨_, _, Strike.assembly h.fair.ci o tk.live v Ω, fun _ => Ticket.clip, fun m le => ?_⟩
  have W : r.W ≠ 0 := tk.live.flat.valid.pos.ne'
  change k * fee P j x m = Worth.mass Ω m * r.W * b.B j
  rw [E, fee_clip le]
  field_simp

lemma locals (wx : Admitted r j x a k) : Locals (pre r j x a) (income r j x k) where
  of_ne e := ⟨_, _, h.localRevenue wx (mass_pos_of_ne e)⟩
  around m := by
    obtain ⟨_, le, pos⟩ := exists_around m
    exact ⟨_, le, _, _, h.localRevenue wx pos⟩

end GoodCab

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
