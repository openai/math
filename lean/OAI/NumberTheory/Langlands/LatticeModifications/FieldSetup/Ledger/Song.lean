module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Airtight
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Choir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Retag
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! Trajectory interface for Direct. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open ArithmeticShtukas.Pulse Tori PlaceTower Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {J : Type}
variable (L : S.Ledger J) (T : l.Stop J) (a b : S.Dial) (j : ℝ)

def song (r : J → Cyc.K p) : Traj p S.Main :=
  (L.track T a b (L.voice T r)).shift j

/-- Local context. -/
structure On (B : Finset Nat.Primes) (P : PlaceTower) : Prop where
  ok : L.OK B
  static : L.Static a
  at_ : L.At T a b
  based : l.τ = P.cast S.split l.v
  outside : p ∉ B
  pristine : S.Pristine p

/-- Laws still required here (in addition to several class parameters). -/
structure Orchestra (l : S.Scope p) : Prop where
  calibrated : Calibrated p
  tuned : Tuned p
  w : S.IsW S.W
  refracts : Refracts l

variable {L T a b} {B : Finset Nat.Primes} {P : PlaceTower}

lemma see_sub {ι : Type} [Fintype ι] [DecidableEq ι]
    (T T' : Traj p ι) (e : T.Λ = T'.Λ) {D}
    (a : Fr.SubTo D T.M T'.M) (b : Fr.SubTo D T'.M T.M) :
    T.See T' 1 D := by
  refine ⟨1,⟨?_,?_,?_⟩, ?_⟩
  · rw [e]
    exact Period.Away.refl _
  · simpa
  · simpa
  · rw [Period.trans, e, map_one, mul_one, mul_inv_cancel]

section Contact
variable [LensAPI] [DiagLaw] [DiagApprox]
variable (h : L.On T a b B P) (o : Orchestra l)
include h o

lemma On.sound :
    ∃ C > 0, ∀ z z', Soft z → Soft z' → ∀ D, 0 ≤ D →
      (∀ i, chord (C * D) (z i) (z' i)) →
      ((L.track T a b z).shift j).See ((L.track T a b z').shift j) 1 D := by
  obtain ⟨C,hc,g⟩ := track_contact T h.pristine (P.lens _ _ (h.pristine.unram _))
    h.based h.ok o.tuned a b j
  refine ⟨C,hc,?_⟩
  intro z z' hz hz' D hD e
  refine see_sub _ _ ?_ (g z z' hz hz' D hD e)
    (g z' z hz' hz D hD (fun i => (e i).symm))
  dsimp only [Traj.shift, track]

lemma On.same {z z'} (hz : Soft z) (hz' : Soft z')
    (e : ∀ d i, chord d (z i) (z' i)) :
    ((L.track T a b z).shift j).Fully ((L.track T a b z').shift j) 1 := by
  obtain ⟨_,_,g⟩ := h.sound j o
  exact fun D => (g _ _ hz hz' (max D 0) (le_max_right ..) (e _)).mono (le_max_left ..)

lemma On.contact :
    ∃ C > 0, ∀ r r', (∀ i, Cyc.Disk (r i)) → (∀ i, Cyc.Disk (r' i)) →
      ∀ D, 0 ≤ D → (∀ i, Cyc.Contact (C * D) (r i) (r' i)) →
      (L.song T a b j r).See (L.song T a b j r') 1 D := by
  obtain ⟨c,_,g⟩ := h.sound j o
  have he : ∀ᶠ C in atTop, ∀ i, c ≤ (p.val : ℝ) ^ T.k i * C := by
    apply eventually_all.mpr
    intro i
    apply (tendsto_id.const_mul_atTop _).eventually (eventually_ge_atTop c)
    exact zpow_pos (by exact_mod_cast p.property.pos) _
  obtain ⟨C,hpos,hC⟩ := ((eventually_gt_atTop (0:ℝ)).and he).exists
  refine ⟨C,hpos, fun r r' hr hr' D hD hc => g _ _ (soft_voice _ _ _) (soft_voice _ _ _) _ hD ?_⟩
  intro i
  apply (voice_contact hr hr' hc i).mono
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC i) hD

variable [ReflexLaws]

lemma On.call [HaveKinematics] {r} {q : l.Quake} {x} (hc : L.Call T r q x)
    (hr : ∀ i, Cyc.Disk (r i)) :
    (L.song T a b j r).Fully ((x.site T.s).path b none j) 1 := by
  obtain ⟨A,hx⟩ := hc.pose
  have he := h.same j o (soft_voice _ _ _)
    (show Soft q.z from soft_tags _) (hc.chord hr)
  have he' := he.trans (track_pose T o.refracts h.ok h.at_ q hc.shape A x hx j)
  rw [mul_one] at he'
  exact he'

lemma On.seed [Finite J] :
    ∀ᶠ n : J → ℤ in atTop,
      let r := fun i => Cyc.base p ((l.v.val.inertiaDeg ℚ : ℤ) * n i)
      ((L.book a j).shot P l.v (L.later T n).x).Fully (L.song T a b j r) 1 := by
  have hv := h.pristine.unram l.v
  filter_upwards [later_forward T hv h.ok h.static j] with n hn
  intro r
  let T' := L.later T n
  let m := fun i => (l.v.val.inertiaDeg ℚ : ℤ) * n i
  let z := fun i => β p (T'.k i)
  have hz : Soft z := by
    simp only [z, β, ← FF_ft, ← octave_z]
    exact soft_tags _
  have hc (d i) : chord d (L.voice T r i) (z i) := by
    have eq : T.k i + L.assign 0 m i = T'.k i := by
      simp only [m, T', later, delay, assign, Pi.add_apply]
      cases L.packet i <;> simp [add_comm]
    simp only [z, ← eq]
    exact voice_base m i d
  have s₁ := qualified h.ok (later_at n hv h.at_) o.w h.outside h.pristine P h.based
    o.calibrated (z := z) (fun _ => rfl) hn
  have s₂ := encore T n o.w hv h.outside h.ok hz.clean (P.lens _ _ hv) h.based a b j
  have s₃ := h.same j o (soft_voice _ _ _) hz hc
  have s := (s₁.trans s₂).trans s₃.symm
  rw [inv_one,mul_one,mul_one] at s
  exact s
end Contact

lemma On.sane [DiagLaw] [ReflexLaws] [HaveKinematics] (h : L.On T a b B P)
    (o : Orchestra l) (r) : (L.song T a b j r).Sane := by
  let q : l.Quake := ⟨T.a, Sum.elim (L.dynamic T r) (fun _ => Coil.pTag p)⟩
  have hp := q.isPose (fits T h.ok h.at_.reads) 1 (MGL.toAuto (L.shifted T.x))
  let Z := fun i => (q.tag i).z
  let aux := fun i => q.diagAux 1 i ()
  have hs := stand_path T Z aux o.refracts h.ok q.clean h.at_ j
  change ((L.track T a b (Z ∘ Sum.inl)).shift j).Sane
  rw [←hs]
  apply l.kinematics.sane _ h.at_.ready
  exact Scope.Quake.Presents.realized (q := q)
    ⟨fun _ => rfl, fun v => (hp.lat T.s v).symm, fun i => (hp.aux T.s i).symm⟩

lemma On.airtight [LensAPI] [DiagLaw] [DiagApprox] [ReflexLaws]
    [HaveKinematics] (h : L.On T a b B P) (o : Orchestra l) :
    _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Airtight L T b j (L.song T a b j ∘ _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.arguments) where
  sane _ := h.sane j o _
  contact := by
    obtain ⟨C,hC,hd⟩ := h.contact j o
    exact ⟨C,hC,fun u v => hd _ _ (fun i => (u i).property.1) (fun i => (v i).property.1)⟩
  call {u} _ _ hc := h.call j o hc fun i => (u i).property.1

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
