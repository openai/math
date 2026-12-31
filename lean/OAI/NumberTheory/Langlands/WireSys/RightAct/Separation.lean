module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.Family
public import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset
public import Mathlib.Data.Finset.Max

/-!
# Simultaneous escape from a latest-axis comparison test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {G : Type} [Group G]
variable {a : S.RightAct G} {I J K : Type} {X : C}

open Filter

/-- Intersection of translates. -/
def meet (a : S.RightAct G) (s : Finset J) (p : J → S.pred X) (z : J → G) :=
  s.inf (fun j => a.act (z j) (p j))

theorem act_meet (a : S.RightAct G) (s : Finset J) (p : J → S.pred X)
    (z : J → G) (g : G) :
    a.act g (a.meet s p z) = a.meet s p (fun j => z j * g) := by
  simp only [meet, RawPP.Hom.app_finset_inf, act_mul, Emb.comp_app]

/-- Pairwise time separation threshold. -/
def Sep (t : G → ℝ) (s : Finset J) (z : J → G) (r : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r ≤ |t (z i) - t (z j)|

/-- Simultaneous finite separation estimate. -/
def Separates (a : S.RightAct G) (t : G → ℝ) : Prop :=
  ∀ {J : Type} (s : Finset J) {X : C} (p : J → S.pred X),
    ∀ ε > (0 : ℝ), ∃ r, ∀ z, Sep t s z r →
      ∀ y, rk (a.meet s p z) ≤ rk (a.meet s p y) + ε

/-- Inputs for separation. The assay compares fixed-latest intersection with an
intersection having that latest condition replaced by an invariant constraint,
up to a rank factor (in application tape wire rank) and small error, once
the other axes are sufficiently early. -/
structure SeparationTest (a : S.RightAct G) (t : G → ℝ) : Prop where
  time (g h : G) : t (g * h) = t g + t h
  shift {X : C} (q x : S.pred X) (b : ℝ) : ∀ ε > (0 : ℝ),
    ∃ g, t g ≤ b ∧ rk (q ⊓ a.act g x) ≤ rk (q ⊓ x) + ε
  assay {J : Type} (s : Finset J) {X : C} (p : J → S.pred X) (q : S.pred X) :
    ∀ ε > (0 : ℝ), ∃ (Y : C) (p' : J → S.pred Y) (c : S.pred Y) (m b : ℝ),
      (∀ g, a.act g c = c) ∧ 0 < m ∧
      ∀ z, (∀ j ∈ s, t (z j) ≤ b) →
        |rk (q ⊓ a.meet s p z) - rk (c ⊓ a.meet s p' z) / m| ≤ ε

namespace SeparationTest

variable {t : G → ℝ} (ht : SeparationTest a t)
include ht

theorem time_inv (g : G) : t g⁻¹ = -t g := by
  have := ht.time g g⁻¹
  have := ht.time g 1
  simp only [mul_inv_cancel, mul_one] at *
  linarith

theorem sep (s : Finset J) (z : J → G) (r : ℝ) (hz : Sep t s z r) (g : G) :
    Sep t s (fun j => z j * g) r := by
  intro i hi j hj h
  simpa [ht.time] using hz i hi j hj h

/-- Move the comparison tuple as a block into sufficiently early times. -/
theorem move (s : Finset J) (p : J → S.pred X) (q : S.pred X)
    (y : J → G) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, (∀ j ∈ s, t (z j) ≤ b) ∧
      rk (q ⊓ a.meet s p z) ≤ rk (q ⊓ a.meet s p y) + ε := by
  obtain ⟨d, hd⟩ := ((s.finite_toSet).image (fun j => t (y j))).bddAbove
  obtain ⟨g, hg, hr⟩ := ht.shift q (a.meet s p y) (b - d) ε hε
  rw [act_meet] at hr
  refine ⟨_, fun j hj => ?_, hr⟩
  rw [ht.time]
  exact (add_le_add (hd ⟨j, hj, rfl⟩) hg).trans (by linarith)

private def Claim (a : S.RightAct G) (t : G → ℝ) (s : Finset J) : Prop :=
  ∀ {X : C} (p : J → S.pred X) (c : S.pred X), (∀ g, a.act g c = c) →
    ∀ ε > (0 : ℝ), ∀ᶠ r in atTop, ∀ z, Sep t s z r →
      ∀ y, rk (c ⊓ a.meet s p z) ≤ rk (c ⊓ a.meet s p y) + ε

private theorem early {s : Finset J} (hs : Claim a t s)
    (p : J → S.pred X) (q : S.pred X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ z, Sep t s z r → (∀ j ∈ s, t (z j) ≤ -r) →
      ∀ y, rk (q ⊓ a.meet s p z) ≤ rk (q ⊓ a.meet s p y) + ε := by
  have he : 0 < ε / 4 := by positivity
  obtain ⟨Y, p', c, m, b, hc, hm, test⟩ := ht.assay s p q _ he
  filter_upwards [hs p' c hc (ε / 4 * m) (mul_pos he hm), eventually_ge_atTop (-b)]
    with r hr hb z hz hz' y
  obtain ⟨u, hu, d⟩ := ht.move s p q y b he
  have e := div_le_div_of_nonneg_right (hr z hz u) hm.le
  rw [add_div, mul_div_cancel_right₀ _ hm.ne'] at e
  linarith [(abs_le.mp (test u hu)).1,
    (abs_le.mp (test z fun j hj => by linarith [hz' j hj])).2]

omit ht in
private theorem normalize [DecidableEq J] (s : Finset J) {k : J} (hk : k ∈ s)
    (p : J → S.pred X) (c : S.pred X) (hc : ∀ g, a.act g c = c)
    (z : J → G) :
    rk (c ⊓ a.meet s p z) =
      rk (c ⊓ p k ⊓ a.meet (s.erase k) p (fun j => z j * (z k)⁻¹)) := by
  rw [← (a.act (z k)⁻¹).rk_app, RawPP.Hom.app_inf, hc, act_meet]
  conv_lhs => rw [← Finset.insert_erase hk]
  simp only [meet, Finset.inf_insert, mul_inv_cancel, act_one, Emb.id_app, inf_assoc]

private theorem claim (s : Finset J) : Claim a t s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro X p c hc ε hε
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact Eventually.of_forall fun _ z _ y => by simpa [meet] using hε.le
    have he (k) (hk : k ∈ s) :=
      ht.early (ih (s.erase k) (s.erase_ssubset hk)) p (c ⊓ p k) hε
    filter_upwards [(eventually_all_finset s).mpr he] with r hr z hz y
    obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun k => t (z k)) hs
    rw [normalize s hk p c hc z, normalize s hk p c hc y]
    apply hr k hk
    · exact ht.sep _ _ _ (fun i hi j hj =>
        hz i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)) _
    · intro j hj
      obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
      rw [ht.time, ht.time_inv]
      have hd := hz k hk j hj' hne.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (hmax j hj'))] at hd
      linarith

theorem separates : a.Separates t := by
  intro J s X p ε hε
  simpa only [top_inf_eq] using (ht.claim s p ⊤ (fun _ => by simp) ε hε).exists

end SeparationTest
end OAI.NumberTheory.Langlands.WireSys.RightAct
