module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
import OAI.NumberTheory.Langlands.Plaque.Geo.Cartogram.Trim
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Exact translates of framed plaques; thinning collars with exact alignment

In exchange, suppose record readings are given on translates only for some
(dense) set of sampled offsets, with continuous value. On an offset bin
we can choose the record at just one sampled translate. Even if not
sampled *in* that bin! There is a large subplaque of that translate
that slides compatibly across the entire bin. Thus can compare readings
there by the collar method.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap

open Set

open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {s t u : S.FanMap} {g h : Offset S.n F}

/-- Exact translation from s to t by g. -/
def ShiftsTo (s t : S.FanMap) (g : Offset S.n F) :=
  s.Slides t g ∧ t.Slides s g⁻¹

lemma ShiftsTo.inv (i : s.ShiftsTo t g) : t.ShiftsTo s g⁻¹ :=
  ⟨i.2,by simpa using i.1⟩

lemma ShiftsTo.mul (i : s.ShiftsTo t g) (j : t.ShiftsTo u h) : s.ShiftsTo u (g*h) :=
  ⟨i.1.mul j.1,by rw [mul_inv_rev]; exact j.2.mul i.2⟩

lemma shiftsTo_one : s.ShiftsTo t 1 ↔ s.front = t.front := by
  rw [ShiftsTo,inv_one, slides_one, slides_one]
  exact subset_antisymm_iff.symm

lemma ShiftsTo.front_eq (i : s.ShiftsTo t g) (j : s.ShiftsTo u g) : t.front = u.front :=
  shiftsTo_one.mp (by simpa using i.inv.mul j)

lemma Slides.before (h : s.Slides t g) (k : u.Sub s) : u.Slides t g := fun _ hu => h (k hu)

lemma ShiftsTo.sub (i : s.ShiftsTo t g) :
    ∀ {u v : S.FanMap}, u.Sub s → u.ShiftsTo v g → v.Sub t := by
  intro u v hsub h
  apply slides_one.mp
  simpa using h.2.mul (i.1.before hsub)

variable (l : S.Scope p) [HaveLocale]
include l

lemma ShiftsTo.mass (i : s.ShiftsTo t g) : t.mass = s.mass :=
  (i.2.le l).antisymm (i.1.le l)

lemma Sub.mass_le (i : s.Sub t) : s.mass ≤ t.mass := (slides_one.mpr i).le l

variable (s)

lemma exists_shift (g : Offset S.n F) : ∃ t : S.FanMap, s.ShiftsTo t g := by
  obtain ⟨t,h,k⟩ := s.exists_translate l g⁻¹
  rw [inv_inv] at k
  exact ⟨_,k,h⟩

lemma tailor {η : ℝ} (he : 0 < η) : ∃ x : S.FanMap, x.Sub s ∧ s.mass < x.mass + η ∧
    ∀ᶠ g in 𝓝 (1 : Offset S.n F), x.Slides s g := by
  let := l.action
  obtain ⟨x,m,h⟩ := (s.cart l).trim l.geometry_OK l.unitK_co he
  refine ⟨ofCart l x, slides_one.mp h.self_of_nhds, ?_, h⟩
  rw [mass,mass,← s.cart_land l, ← (ofCart l x).cart_land l]
  exact m

variable {E : Type*} [PseudoMetricSpace E]
  (Ω : Jordan (Offset.Haar S.n F S.b))
  (w : Offset S.n F → Offset S.n F)
  (r : Offset S.n F → E)
  (T : Set (Offset S.n F))

/-- Sample a reading and a collar on each bin.
`w g` is the translation at offset g; can be the identity or inversion.
The collar z slides into the original with exactly aligned markings, throughout
the bin closure. It is a framed submap of **any** exact translate used at the sample,
so can be used regardless of the particular translated representation. -/
theorem sample_tailor {η ε : ℝ} (he : 0 < η) (hd : 0 < ε) (hT : closure T = closure (Ω : Set _))
    (hw : Continuous w) (hr : ContinuousOn r (closure (Ω : Set _))) :
    ∀ᶠ p : Finpartition Ω in atBot, ∀ m ∈ p.parts,
      ∃ g ∈ T, ∃ z : S.FanMap, s.mass < z.mass + η ∧
        (∀ y, s.ShiftsTo y (w g) → z.Sub y) ∧
        ∀ h ∈ closure (m : Set _), dist (r h) (r g) < ε ∧ z.Slides s (w h)⁻¹ := by
  obtain ⟨x,hx,mx,u⟩ := s.tailor l he
  let C := closure (Ω : Set (Offset S.n F))
  let good (g h) := h ∈ C → dist (r h) (r g) < ε ∧ x.Slides s (w g * (w h)⁻¹)
  have near (k) (hk : k ∈ C) : ∃ V ∈ 𝓝 k, ∃ g ∈ T, ∀ h ∈ V, good g h := by
    have m : Tendsto (fun v => w v.1 * (w v.2)⁻¹) (𝓝 (k,k)) (𝓝 (1 : Offset S.n F)) := by
      simpa using (hw.continuousAt.tendsto.comp (continuous_fst.continuousAt (x := (k,k))).tendsto).mul
        (hw.continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto).inv
    have ms := m.eventually u
    rw [nhds_prod_eq] at ms
    obtain ⟨A,hA,B,hB,h⟩ := mem_prod_iff.mp ms
    obtain ⟨R,hR,hR'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp <|
      hr k hk <| Metric.ball_mem_nhds _ (half_pos hd)
    have : k ∈ closure T := hT.symm ▸ hk
    obtain ⟨g,⟨ga,gr⟩,gt⟩ := mem_closure_iff_nhds.mp this _ (inter_mem hA hR)
    have gc : g ∈ C := (le_of_eq hT) (subset_closure gt)
    refine ⟨_, inter_mem hB hR, g, gt, fun y ⟨yb,yr⟩ yc => ⟨?_, @h (g,y) ⟨ga,yb⟩⟩⟩
    apply (dist_triangle_right (r y) (r g) (r k)).trans_lt
    exact (add_lt_add (Metric.mem_ball.mp (hR' ⟨yr,yc⟩)) (Metric.mem_ball.mp (hR' ⟨gr,gc⟩))).trans_eq
      (add_halves ε)
  choose! V hV h using near
  apply (Ω.eventually_small V hV).mono
  intro p hp m hm
  obtain ⟨k,hk,hkm⟩ := hp m hm
  obtain ⟨g,hg,gV⟩ := h k hk
  obtain ⟨z,hz⟩ := x.exists_shift l (w g)
  refine ⟨g,hg,z,by rwa [hz.mass l],fun _ hy => hy.sub hx hz,?_⟩
  intro t ht
  obtain ⟨m',h'⟩ := gV t (hkm ht) (closure_mono (show (_ : Set _) ⊆ Ω from p.le hm) ht)
  exact ⟨m',by simpa using hz.2.mul h'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap
