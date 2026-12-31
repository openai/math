module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Moon
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Whorl
import OAI.NumberTheory.Langlands.LatticeModifications.Masque

/-!
# Pulling back a stencil through a spin

Clearance in general mode gives clearance in the rig at a smaller depth.
For toric mode use a spinner lighting the prescribed tags. Use a
sketch of unrotated targets, with accuracy costing the lens factor.
The resulting low outputs have bounded endpoint (indeed bound zero).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace Anchor
open Filter
variable {a : S.QuakeShape}

open Tags.String FieldSetup Scope

variable {n : Bower l a} {m : Mode n}

def Mode.Preferred (m : Mode n) (v : n.nest.Spinner) : Prop :=
  ∀ z ∈ m.light, v.Lit z

lemma Mode.exists_preferred (m : Mode n) (h : n.nest.Spun) :
    ∃ v, m.Preferred v := by
  cases eq : m.light with
  | none =>
    obtain ⟨v⟩ := h
    exact ⟨v,by simp [Preferred,eq]⟩
  | some z =>
    obtain ⟨v, lit⟩ := m.shines z (by simp [eq])
    exact ⟨v,by simpa [Preferred,eq]⟩

variable (v : n.nest.Spinner)

abbrev tone (z : S.Timbre p) := turned v.k z
abbrev lens : ℝ := (p:ℝ)^v.n

lemma lens_pos : 0 < lens v :=
  pow_pos (by exact_mod_cast p.property.pos) _

lemma turn_cm (z : S.Timbre p) B :
    v.e z (n.cm B z) = v.rig.cm B (tone v z) :=
  v.cm z B _

structure Design (m : Mode n) (E : ℕ → ℕ) (C price : ℝ) where
  sketch : Sketch m
  t : ℝ
  pos : 0 < t
  accurate : lens v * t ≤ sketch.H
  low {z} (hz : m.OK sketch.H z) (k : ℕ) (u : v.rig.U (tone v z))
      (hu : Rig.Tested u (E k) C)
      (d) (hd : d ∈ Rig.levels S k) (x : v.rig.String (tone v z)) (hx : x.Bounded k) :
    ∃ y ∈ sketch.list,
      (v.e z (y z)).Bounded 0 ∧
      ∃ e ∈ Rig.levels S (E k), ∀ D ≥ t, ∀ y' : v.rig.String (tone v z), Synch t (v.e z (y z)) y' →
        ∃ x', Synch D y' x' ∧ u e x' ≤ u d x + price * D

private def pull (c : v.rig.Channel) : Target l a :=
  fun z => (v.e z).symm ((c.y (tone v z)).adorn n.base)

private lemma roll_pull (c : v.rig.Channel) (z) :
    v.e z (pull v c z) = (c.y (tone v z)).adorn n.base :=
  Equiv.apply_symm_apply ..

private lemma pull_cm (B) :
    pull v (v.rig.toric B) = n.cm (n.base * B) := by
  funext z
  apply (v.e z).injective
  rw [roll_pull, turn_cm]
  exact Rig.adorn_cm ..

variable {v} {E : ℕ → ℕ} {C price : ℝ}

private lemma design_of
    {t h : ℝ} {P list} (ht : 0 < t) (hh : 0 < h)
    (st : Rig.Stencil v.rig.native E C price t h P list)
    {H} (acc : lens v * t ≤ H)
    (band : ∀ {z}, m.OK H z → P (tone v z))
    (toric : m.light ≠ none → list ⊆ Set.range v.rig.toric) :
    Nonempty (Design v m E C price) := by
  classical
  let δ := min m.d (h / lens v)
  have pos := lens_pos v
  have margin : 0 < δ := lt_min m.pos (div_pos hh pos)
  let s := st.finite.toFinset.image (pull v)
  let sk : Sketch m :=
    { H := H
      pos := (mul_pos pos ht).trans_le acc
      δ := δ
      margin := margin
      list := s.filter (m.Good H δ)
      good := fun _ e => (Finset.mem_filter.mp e).2 }
  refine ⟨sk,t,ht,acc,?_⟩
  intro z hz k u hu d hd x hx
  obtain ⟨c,hc,w⟩ := Rig.lowPaint n.base st (band hz) k hu d hd x hx
  have through {z} (ok : m.OK H z) : Synch δ n.ref (pull v c z) := by
    refine (n.synch (ok.1.symm.mono (min_le_left ..)) n.base).trans ?_
    have hi : Synch h (v.e z (n.cm n.base z)) (v.e z (pull v c z)) := by
      rw [roll_pull, turn_cm]
      simpa only [Rig.center, Rig.adorn_cm, mul_one] using
        Rig.adorn_synch n.base (st.near (band ok) c hc)
    have le : lens v * δ ≤ h := (le_div_iff₀' pos).mp (min_le_right ..)
    simpa only [Equiv.symm_apply_apply] using
      (v.spin z).symm.synch margin (hi.mono le)
  refine ⟨pull v c, Finset.mem_filter.mpr ⟨?_,through,?_⟩, ?_⟩
  · exact Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hc)
  · intro hm
    obtain ⟨B,rfl⟩ := toric hm hc
    refine ⟨_,pull_cm ..,δ,margin,(through hz).trans ?_⟩
    rw [pull_cm]
    exact n.synch (hz.1.mono (min_le_left ..)) _
  · rw [roll_pull]
    exact ⟨((st.near (band hz) c hc).bounded_iff hh).mp (v.rig.cm_bound ..), w⟩

lemma positive_floor {ι : Type} [Finite ι] {f : ι → ℝ} (p : ∀ i, 0 < f i) :
    ∃ a > 0, ∀ i, a ≤ f i := by
  have : ∀ᶠ a in nhdsWithin 0 (Set.Ioi 0), ∀ i, a ≤ f i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (p i))
  have pos : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a := self_mem_nhdsWithin
  exact (pos.and this).exists

private lemma clear_tone (m : Mode n) (v : n.nest.Spinner) :
    ∃ h > 0, ∀ {H z}, m.OK H z → Rig.Clear (4*h) (tone v z) := by
  have hp : (0:ℝ) < p := by exact_mod_cast p.property.pos
  obtain ⟨d,hd,low⟩ := positive_floor
    (fun i => mul_pos (zpow_pos hp (v.k i)) m.pos)
  refine ⟨min d m.d / 4, div_pos (lt_min hd m.pos) (by norm_num), ?_⟩
  intro H z hz
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  have eq : turned v.k (Cradle.residual S p) = Cradle.residual S p := by
    funext i
    cases i with
    | inl => exact Tag.F_residual ..
    | inr => rfl
  change TagSynch _ _ (Cradle.residual S p)
  rw [← eq]
  exact turned_synch _ (min_le_right ..) (fun i => min_le_of_left_le (low i)) hz.1

lemma exists_design (pv : m.Preferred v) (esc : v.rig.Full E)
    (hC : 0 ≤ C) (hp : 0 < price) :
    Nonempty (Design v m E C price) := by
  cases eq : m.light with
  | none =>
    obtain ⟨h,hh,cl⟩ := clear_tone m v
    obtain ⟨t,ht,list,st⟩ := esc.test hC hp h hh
    exact design_of ht hh st le_rfl (fun hg => cl hg) (fun ne => (ne eq).elim)
  | some z =>
    have mem : z ∈ m.light := by simp [eq]
    obtain ⟨β,hl⟩ := pv _ mem
    obtain ⟨t,ht,list,-,st⟩ := esc.torus hC hp hl
    obtain ⟨H,ok⟩ := turned_continuous p v.k t
    have gt : (1:ℝ) < p := by exact_mod_cast p.property.one_lt
    exact design_of ht (Real.log_pos gt) st (le_max_right H _)
      (fun hz => ok ((hz.2 z mem).mono (le_max_left ..)))
      (fun _ => Set.image_subset_range ..)

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
