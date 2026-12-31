module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Arena.Moment
public import OAI.NumberTheory.Langlands.WeightMonodromy.MeterAPI

/-!
# Activation reduces to an unfolding property

To read a slot it is necessary, for short clean slots also sufficient,
to pass a kernel-test for each label in a common auxiliary arena.
The arena may depend on the finite list of tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Slots

open MT NumberField

variable {K : GField} {p : ℕ} [Fact p.Prime] {B : Bank}

/-- A box, as parameter pack. -/
structure Quiz (K : GField) where
  band : Band K.G
  cut : Cut
  meas : MeasurableSet cut
  order : ℕ
  height : ℝ

def Quiz.plate (q : Quiz K) (c : K.G) :=
  Slots.plate (q.band.fiber c) q.cut q.height

/-- An auxiliary arena with designated model inputs and equations. -/
structure FieldTest {B : Bank} (m : Model B) (K : GField) where
  ring : Type
  [comm : CommRing ring]
  embed : 𝓞 K →+* ring
  arena : Arena m ring
  letter : K.G → ring

attribute [instance] FieldTest.comm

variable {m : Model B}

def FieldTest.pass (F : FieldTest m K) (q : Quiz K) (v : Ω → 𝓞 K) : Prop :=
  ∀ c, (fun w => F.embed (v w)) ∈ F.arena.win (F.letter c ^ q.order) (q.plate c)

structure Unfolds (S : Slots B.geo K) (σ : K →+* Cp p)
    (F : FieldTest m K) (q : Quiz K) : Prop where
  adm (c) : F.arena.adm (q.plate c)
  pass {v} : m.Ear (S.box q.band q.cut q.order q.height) v → F.pass q v
  finish : q.band.span ≤ Real.log p → Clean K σ q.band →
    ∀ {v}, m.Tap (fun _ => 0) v → F.pass q v →
      m.Ear (S.box q.band q.cut q.order q.height) v

structure Powered (B : Bank) (S : Slots B.geo K) (σ : K →+* Cp p) : Prop
    extends Geometry S σ where
  lit (J) {s} (hs : MeasurableSet s) (n h) :
    Echo.Lit B (S.box J s n h) s (max h 0)
  unfold_all (m : Model B) (qs : Finset (Quiz K)) {g : Image} (hg : Frame g) :
    ∃ F : FieldTest m K, F.arena.adm g ∧ ∀ q ∈ qs, Unfolds S σ F q

open Filter MeasureTheory

private lemma fiber_ae {G : Type} (J : Band G) (c : G) :
    ∀ᵐ z ∂volume, z ∈ J.fiber c → z ∈ interior (J.fiber c) := by
  obtain ⟨a,h⟩ := J.compactStep.exists_grid
  have e : ∀ᵐ z ∂volume, z ∉ a := by
    rw [ae_iff]
    simpa using a.finite_toSet.measure_zero (μ := volume)
  filter_upwards [e] with z hz
  intro hm
  rw [mem_interior_iff_mem_nhds]
  have e : ∀ᶠ y in nhds z, ∀ x ∈ a, x ≤ z ↔ x ≤ y := by
    rw [eventually_all_finset]
    intro x hx
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hx hz) with hl|hg
    · exact (lt_mem_nhds hl).mono fun _ hy => iff_of_true hl.le hy.le
    · exact (gt_mem_nhds hg).mono fun _ hy => iff_of_false hg.not_ge hy.not_ge
  exact e.mono fun _ hy => Eq.mp (congrFun (h hy) c) hm

variable [B.OK] [FiniteAPI B.geo] [TapAPI B]

lemma Powered.active [Echo.MeterAPI B] {S : Slots B.geo K} {σ}
    (h : Powered B S (p := p) σ) :
    Active B S σ where
  toGeometry := h.toGeometry
  lit := h.lit
  binary := by
    classical
    intro i J₁ J₂ J s₁ s₂ s h₁ h₂ hs short clean n t₁ t₂ t a₁ a₂ pay m x y tx ty rx ry
    have low : m.Tap (fun _ => 0) (fun w => x w * y w) :=
      (rx.low.pair ry.low (.const 0)).map (fun a => a.1 * a.2)
    rw [step, Model.ear_finset_sup _ _ low]
    intro j hj
    rw [Finset.mem_range] at hj
    let q₁ (k) : Quiz K := ⟨J₁,s₁,h₁.meas,k+1,t₁ k⟩
    let q₂ (k) : Quiz K := ⟨J₂,s₂,h₂.meas,k+1,t₂ k⟩
    let q : Quiz K := ⟨J,s,hs.meas,j+1,t j⟩
    let qs := insert q ((Finset.range n).image q₁ ∪ (Finset.range n).image q₂)
    obtain ⟨F,-,hF⟩ := h.unfold_all m qs frame_zero
    have b₁ (k) (hk : k < n) := hF (q₁ k) (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))))
    have b₂ (k) (hk : k < n) := hF (q₂ k) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))))
    have b := hF q (Finset.mem_insert_self ..)
    refine b.finish short clean low ?_
    intro c
    simp only [map_mul]
    refine F.arena.binary h₁ h₂ (f := fun k => (q₁ k).plate c)
      (g := fun k => (q₂ k).plate c)
      (fun k hk => (b₁ k hk).adm c) (fun k hk => (b₂ k hk).adm c)
      (fun k l le hl => .of_forall (Slots.plate_mono _ _ (a₁ (le.trans_lt hl) hl le)))
      (fun k l le hl => .of_forall (Slots.plate_mono _ _ (a₂ (le.trans_lt hl) hl le)))
      (tx.map F.embed) (ty.map F.embed) ?_ ?_ hj (b.adm c)
      (fun k l hkl => Arena.charge_plate h₁ h₂ pay c (fiber_ae ..) hj hkl)
    · exact fun k hk => (b₁ k hk).pass
        (rx.mono (Finset.le_sup (f := fun k => S.box J₁ s₁ (k+1) (t₁ k))
          (Finset.mem_range.mpr hk))) c
    · exact fun k hk => (b₂ k hk).pass
        (ry.mono (Finset.le_sup (f := fun k => S.box J₂ s₂ (k+1) (t₂ k))
          (Finset.mem_range.mpr hk))) c

local notation "K₀" => (⊥ : GField)

private lemma clean_bot (σ : K₀ →+* Cp p) (J : Band (K₀).G) : Clean K₀ σ J := by
  intro _ a b _ _ _
  have e : a.toRingHom.comp LField.botEquiv.symm.toRingHom =
      b.toRingHom.comp LField.botEquiv.symm.toRingHom := Subsingleton.elim _ _
  ext x
  obtain ⟨y,rfl⟩ := LField.botEquiv.symm.surjective x
  exact DFunLike.congr_fun e y

private lemma radial_short (p : ℕ) [Fact p.Prime] {G : Type} [Nonempty G]
    {r : ℝ} (hr : 0 < r) :
    (radial (G := G) r (2*r)).span ≤ Real.log p := by
  have e : (radial (G := G) r (2*r)).slopes =
      Set.Ico (-Real.log (2*r)) (-Real.log r) := by
    ext y; exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨Classical.ofNonempty,h⟩⟩
  have l : -Real.log (2*r) < -Real.log r :=
    neg_lt_neg (Real.log_lt_log hr (by linarith))
  rw [Band.span, Band.right, Band.left, e,
    csSup_Ico l, csInf_Ico l, Real.log_mul (by norm_num) hr.ne']
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  linarith [Real.log_le_log (by norm_num) hp]

private def onSignals {R S} [CommRing R] [CommRing S] (f : R →+* S) :
    Signals R →+* Signals S where
  toFun v w := f (v w)
  map_add' _ _ := funext (fun _ => map_add ..)
  map_mul' _ _ := funext (fun _ => map_mul ..)
  map_zero' := funext (fun _ => map_zero ..)
  map_one' := funext (fun _ => map_one ..)

open Arena Pulse

lemma Powered.high {S : Slots B.geo K₀} {σ}
    (pw : Powered B S (p := p) σ) : High B S where
  activate := by
    classical
    intro i drive home x D hp k hk d _ hd H r G hH hr hG m M V L hM hV marker hL guards
    let T : Target := ⟨i,drive,home,x,D,hp,k,H,r,hk,hH,hr⟩
    let q : Quiz K₀ :=
      ⟨radial (r / (10^6*(k:ℝ))) (6*r), drive, hp.drive_sector.meas, 1, 100*(k:ℝ)^3*H⟩
    let q' : Quiz K₀ := ⟨radial r (2*r),home,hp.home_sector.meas,k,H⟩
    obtain ⟨F,hF,h⟩ := pw.unfold_all m {q,q'} T.test_frame
    refine (h q' (by simp)).finish (radial_short p hr) (clean_bot _ _) ?_ ?_
    · exact habitat_floor T.wall_sector.region (mul_mem
        (moment_wall (p := T) hM hL) (house_face T.drive_sector hV))
    intro c
    have b := h q (by simp)
    change onSignals F.embed (center M L d * V) ∈ F.arena.win (F.letter c^k) T.target
    rw [map_mul, map_center]
    have marker' := b.pass marker c
    rw [show q.order = 1 from rfl, pow_one] at marker'
    refine Arena.high (p := T) (b.adm c) hF hd hG
      (M := onSignals F.embed M) (V := onSignals F.embed V)
      (L := fun j => onSignals F.embed (L j))
      (hM.map F.embed) (hV.map F.embed) marker'
      (fun j hj => (hL j hj).map F.embed) ?_
    intro j hj hj'
    rw [← map_center]
    exact (guards j hj hj').map F.embed

end OAI.NumberTheory.Langlands.WeightMonodromy.Slots
