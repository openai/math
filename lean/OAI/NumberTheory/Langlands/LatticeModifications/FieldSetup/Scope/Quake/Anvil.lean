module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Promotion
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox
import OAI.NumberTheory.Langlands.WittVector.Unit
import OAI.NumberTheory.Langlands.BallField
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-!
# Translating between hits, plates, accuracy, writings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

open ArithmeticGeometry.Langlands

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}

abbrev D (p : Nat.Primes) := Tags.depth p (Grain p)
abbrev I (q : l.Quake) (j : S.clock.Panel) (t : ℝ) :=
  Tags.integralDepth p (Grain p) t ⊔ Ideal.span {(q.tag j).α}

lemma Danti : Antitone (D p) := Tags.completeDepth_depth.anti
lemma Ianti {j} : Antitone (I q j) :=
  fun _ _ le => sup_le_sup_right (Tags.intDepth_anti le) _

lemma pgt : 1 < (p : ℝ) := Nat.one_lt_cast.mpr p.property.one_lt

open _root_.WittVector Filter Topology
lemma terminal_digit {j} {x : Ainf p} {t d : ℝ} (hd : t < d)
    (h : x ∈ I q j t)
    (stop : ∀ s, t < s → s ≤ d → x ∉ I q j s)
    (b : unitBall (Grain p)) (hb : ‖b‖ = Real.exp (-t)) :
    ∃ u : (Ainf p)ˣ, (q.tag j).α ∣ x - teichmuller p b * u := by
  have e : Depth p b.val (t / Real.log p) := by
    change ‖b‖ = _
    have hp := @pgt p
    rw [hb, pRad, Real.rpow_def_of_pos (by linarith)]
    have := Real.log_pos hp
    congr 1; field_simp
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨w,rfl⟩ := (Witt.mem_bracket_iff_dvd_of_scaled b e
    ⟨_,mul_inv_cancel₀ e.ne_zero,e.inv⟩ y).mp hy
  suffices hu : IsUnit w from ⟨hu.unit, by simpa using Ideal.mem_span_singleton.mp hz⟩
  rw [WittVector.isUnit_iff_coeff_zero, unitBall.isUnit_iff]

  by_contra hne
  have hw : ‖constantCoeff w‖ < 1 := lt_of_le_of_ne (unitBall.norm_le_one _) hne
  obtain ⟨r,hr,hα⟩ := (q.tag j).deep
  have ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖constantCoeff w‖ < Real.exp (-a) :=
    continuousAt_id.neg.rexp.continuousWithinAt.eventually (lt_mem_nhds (by simpa))
  obtain ⟨a, ha, ha', ha''⟩ := (ev.and (Ioo_mem_nhdsGT (lt_min hr (sub_pos.mpr hd)))).exists
  apply stop (t+a) (by linarith) (by linarith [(lt_min_iff.mp ha'').2])
  refine add_mem ?_ (Submodule.mem_sup_right hz)
  exact ((q.tag j).radius_mul ha'.le (Tags.intDepth_anti (lt_min_iff.mp ha'').1.le hα)
    (Tags.teich_integralDepth.mpr hb.le) (by simpa) w).mpr ha.le

lemma boxOK (q : l.Quake) (s : Bool) : (q.tags s).BoxOK (D p) p :=
  Tags.ofTag_boxOK ..

abbrev Key (j : S.clock.Panel) := Fin (S.clock.dim j)
def start (i : S.Leg) : Key (S := S) (.inl i) :=
  ⟨0,show 0 < S.n - 1 by have := S.hn; omega⟩

lemma readTag_ring (q : l.Quake) (r : S.Reading) (j) :
    algebraMap (Ainf p) (FrameRing p) (q.tag j).α = (q.readTag r j).val := by
  simp [readTag, tags, Tags.ofTag_z, QuakeShape.spot, Tag.z_val]

abbrev Input (r : S.Reading) (x y : q.Pair) (j) (d : ℝ) :=
  Coset.Close (D p d) (x.prev r j) (y.prev r j)
abbrev Output (r : S.Reading) (x y : q.Pair) (j) (d : ℝ) :=
  Coset.Close (D p d) (x.post r j) (y.post r j)

abbrev Plate (X : q.Loupe r) (y : q.Pair) (j) (d : ℝ) (a) :=
  (q.shape.mark r j).Plates (q.readTag r j) (X.frame j) (D p d)
    (y.prev r j) (y.post r j) a

variable {X : q.Loupe r} {y : q.Pair} {j : S.clock.Panel} {d : ℝ}
  {a : (q.shape.mark r j).UpperIdx → Ainf p}

lemma plate_zero :
    Plate X y j d 0 ↔ Input r X.center y j d ∧ Output r X.center y j d := by
  rw [Plate, Step.plates_zero, X.pre, X.post]

lemma plate_iff (h : Plate X y j d a) (b) :
    Plate X y j d b ↔ ∀ k, a k - b k ∈ I q j d := by
  rw [I, ← Tags.comap_depth,
    ← Step.close_stroke_iff _ (readTag_ring ..) (.refl _ (X.frame j))]
  exact ⟨fun hb => h.post.trans hb.post.symm,
    fun e => ⟨h.pre, e.symm.trans h.post⟩⟩

lemma plate_hits (h : Plate X y j d a) (k) :
    X.Hits y ⟨j,k⟩ d ↔ a (q.shape.markCoord r j k) ∈ I q j d := by
  classical
  constructor
  · rintro ⟨b, hb, hp⟩
    simpa [hb] using (plate_iff h b).mp hp (q.shape.markCoord r j k)
  · intro he
    refine ⟨Function.update a (q.shape.markCoord r j k) 0, Function.update_self ..,
      (plate_iff h _).mpr (fun i => ?_)⟩
    by_cases hi : i = q.shape.markCoord r j k
    · simpa [hi]
    · simp [Function.update_of_ne hi]

lemma hits_all :
    (∀ k, X.Hits y ⟨j,k⟩ d) ↔ Input r X.center y j d ∧ Output r X.center y j d := by
  rw [← plate_zero]
  refine ⟨fun h => ?_, fun hp k => hp.raster rfl⟩
  cases isEmpty_or_nonempty (Key (S := S) j) with
  | inr hn =>
    obtain ⟨a,-,hp⟩ := h hn.some
    refine (plate_iff hp 0).mpr fun i => ?_
    obtain ⟨k,rfl⟩ := (q.shape.markCoord r j).surjective i
    simpa using (plate_hits hp k).mp (h k)
  | inl hem =>
    have hpre : Coset.Close (D p d) (Coset.mk (Ainf p) (X.frame j)) (y.prev r j) := by
      rw [X.pre]
      cases j with
      | inl i => exact (hem.false (start i)).elim
      | inr i => exact .refl ..
    have : IsEmpty (q.shape.mark r j).UpperIdx := ⟨fun i =>
      hem.false ((q.shape.markCoord r j).symm i)⟩
    exact ⟨hpre, Step.close_stroke_empty _ (readTag_ring ..) (y.modifies r j) hpre 0⟩

lemma shell_accuracy {z} (hy : y ∈ X.shell z) (hz : ∀ k, d ≤ z ⟨j,k⟩) :
    Input r X.center y j d ∧ Output r X.center y j d :=
  hits_all.mp fun k => (hy.2 _).mono (hz k)

/-- Pivot certificate. -/
structure Scribe (X : q.Loupe r) (y : q.Pair) (j) (d : ℝ) (a : (q.shape.mark r j).UpperIdx → Ainf p)
    (f : q.shape.InkFrame r j (FrameRing p)) : Prop where
  agree : Gauge.Congr (D p d) (X.frame j) f
  prev : Coset.mk (Ainf p) f = y.prev r j
  post : Coset.mk (Ainf p) ((q.shape.mark r j).ink f a *
    (q.shape.mark r j).diag (q.readTag r j)) = y.post r j

lemma scribe_center : Scribe X X.center j d 0 (X.frame j) :=
  ⟨.refl .., X.pre j, by simpa using X.post j⟩

lemma Scribe.plate {f} (h : Scribe X y j d a f) : Plate X y j d a :=
  Step.Plates.congr ⟨by rw [h.prev]; rfl, by rw [h.post]; rfl⟩ h.agree.symm

lemma Scribe.writes {f} (h : Scribe X y j d a f) : X.Writes y j d a where
  pivot := ⟨f, h.agree, h.prev, h.post⟩
  hits k _ _ le := by
    rw [sup_comm]
    exact plate_hits (h.plate.mono (Danti le)) k
  unit k t _ lt he :=
    terminal_digit lt ((plate_hits (h.plate.mono (Danti lt.le)) k).mp ((he t).mpr le_rfl))
      fun s gt le hs => gt.not_ge ((he s).mp ((plate_hits (h.plate.mono (Danti le)) k).mpr hs))


lemma exists_scribe {z} (hy : y ∈ X.shell z) (hz : ∀ k, 0 < z ⟨j,k⟩)
    (hd : 0 < d) (hi : Input r X.center y j d) : ∃ a f, Scribe X y j d a f := by
  obtain ⟨t, ht, htd, hz'⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ d ∧ ∀ k, t ≤ z ⟨j,k⟩ := by
    exact (Eventually.and self_mem_nhdsWithin
      ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hd)).and
       (eventually_all.mpr fun k => eventually_nhdsWithin_of_eventually_nhds
         (ge_mem_nhds (hz k)))) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ d ∧ ∀ k, t ≤ z ⟨j,k⟩).exists
  rw [Input, ← X.pre] at hi
  obtain ⟨f,hf,hc⟩ := hi.frame
  have hp := plate_zero.mpr (shell_accuracy hy hz')
  obtain ⟨ink,hink,_⟩ := Step.exists_stroke _ (readTag_ring ..)
    ((boxOK q false).jac ht) (y.modifies r j) hp.pre hp.post
  exact ⟨ink f, f, hc, hf, (hink f hf (hc.mono (Danti htd))).2⟩
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
