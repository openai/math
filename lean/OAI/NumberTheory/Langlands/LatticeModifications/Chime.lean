module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flex
public import OAI.NumberTheory.Langlands.LatticeModifications.Stave
public import OAI.NumberTheory.Langlands.LatticeModifications.Clarity
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Clarity.Lucid
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.PostBox

/-!
# Voltages of chimes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter FieldSetup FieldSetup.Scope
set_option autoImplicit false

variable [HaveKinematics] [GenericKit.{0}] {K : LabelKit} {M : RateAtlas K}

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {i : I}
  {h g a R δ : ℝ}

lemma FieldSetup.Spring.chord
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {q : l.Quake} {s} {X Y : q.Site s}
    {D : Vox M p C} {m t x j v} {u : ℝ}
    (ha : S.Spring t x m j h (g+δ) R v)
    (hu : 0 < u) (air : D.OnAir S.chassis x m)
    (hx : D.ClearSong x (X.songs t m j)) (hy : D.ClearSong x (Y.songs t m j))
    (ht : Ordered p q.shape s t)
    (hl : X.label = Y.label)
    (hz : q.Tunes s X.string Y.string (fun k => u*R * v k)) :
    D.InChord x (X.songs t m j) (Y.songs t m j) (u*h) g δ := by
  obtain ⟨T,hT,h,hbill⟩ := ha
  obtain ⟨d,hb,hd,he⟩ := hz
  refine ⟨u*T,mul_pos hu hT,by rwa [mul_div_mul_left _ _ hu.ne'],
    hx.1, hy.1, air.see hx.2 hy.2 (by positivity) (fun row => ?_)⟩
  rw [← map_one (S.move (S.chassis.summand m j row))]
  exact Quake.Site.see_box hb hd (by rwa [Y.offset_one])
    (l.kinematics.sorted (subset_closure ht) _) (by positivity)
    (fun k => by
      rw [he,mul_left_comm _ u,mul_assoc u,mul_assoc u]
      dsimp only
      rw [mul_assoc u R]
      exact mul_le_mul_of_nonneg_left (hbill row _) hu.le) _

namespace Fleet

open CategoryTheory.Langlands

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {D : ∀ i, Vox M p (C i)} {f : Fleet M p}
  {B : Badges} {b : Badge} {k : ℕ} {tip : Badge → ℝ}

omit [HaveKinematics] in
private lemma aired (fb : f.Feedback) (hD : ∀ i, f.has (D i)) (hv : r.Valid U A) (hb : b ∈ A) :
    ∀ᶠ i in U.f, (D i).OnAir S.chassis (r.x b) (r.micro i b) :=
  ((tendsto_comap_iff.mpr (hv.flight.big _ hb)).eventually (fb S.chassis (r.x b))).mono
    fun i hi => hi (hD i)

variable (fb : f.Feedback) (hc : f.Clarity l) (hD : ∀ i, f.has (D i))
  (hv : r.Valid U A) (hf : r.Fast U A k b)
  (hh : 0 < h) (hr : 0 < R) (ha : 0 < a) (hd : 0 < δ)
  (hB : B ⊆ A.atSlot k) (hv' : r.Valid U B)
  (ht : b ∈ B → h < R * tip b) (hz : ∀ c ∈ B, c ≠ b → tip c = 0)
include fb hc hD hv hf hh hr ha hB hv'

section Fair
include hd ht hz

private lemma chimed (n : ℕ) (c : B) :
    ∀ᶠ i in U.f, ∀ u, 0 < u → ∀ X Y : r.poses B i, r.Chime i b R a u X Y →
      r.Court B n i X → r.Court B n i Y → ∀ j,
      (D i).InChord (r.x c) (r.joints B i X c j) (r.joints B i Y c j)
        (u*h) ((r.micro i c).fee (tip c) j) ((r.micro i c).fee δ j) := by
  classical
  let v := if c.val = b then r.range b else fun _ => a
  have hspring : ∀ᶠ i in U.f,
      S.Spring ((r.s i).color c.val.col) (r.x c) (r.micro i c) none h
        (tip c + δ) (R*r.sprint b i) v := by
    by_cases he : c.val = b
    · subst b
      have hg : 0 < tip c := pos_of_mul_pos_right (hh.trans (ht c.2)) hr.le
      simpa [v] using hv'.spring_fast c.2 hh hg (ht c.2) hd
    · simpa [v,he,hz c c.2 he] using hv.spring_slow hf (hB c.2) he hh hr ha hd
  filter_upwards [hspring, aired fb hD hv' c.2, hc.joint hD hv' n c, hv'.keeps_strict,
    hv'.s.side _ c.2, hv.spring_workers hf (hB c.2) hh hr ha (hv'.s.color _ c.2)]
    with i hs air hc' hk hi hwork u hu X Y hch hx hy j
  have hm : c.val.slot ∈ B.slots := Finset.mem_image_of_mem Badge.slot c.2
  have hl : (X.site (r.s i) c hm).label = (Y.site (r.s i) c hm).label := by
    change (Offset.adel (X.offset c))⁻¹ • X.label ⟨_,hm⟩ =
      (Offset.adel (Y.offset c))⁻¹ • Y.label ⟨_,hm⟩
    rw [hch.label,hch.offset]
  cases j with
  | none =>
    refine hs.chord hu air (hc' _ hx _) (hc' _ hy _) (hk _ c.2) hl ?_
    change Quake.Tunes _ _ ((X.pair ⟨_,hm⟩).string _) ((Y.pair ⟨_,hm⟩).string _) _
    by_cases he : c.val = b
    · rw [hi, congrArg Badge.col he]
      unfold v; rw [ite_eq_left he]; exact hch.fine _
    · unfold v; rw [ite_eq_right he]; exact hch.coarse _ _
  | some j =>
    have hwork := hwork j
    rw [← add_zero (0 : ℝ)] at hwork
    exact hwork.chord hu air (hc' _ hx _) (hc' _ hy _) (hk _ c.2) hl
      (hch.coarse ⟨_,hm⟩ _)

lemma chime_fair (n : ℕ) :
    ∀ᶠ i in U.f, ∀ u, 0 < u → ∀ X Y : r.poses B i, r.Chime i b R a u X Y →
      r.Court B n i X → r.Court B n i Y →
      r.FairChord B i (D i) X Y (u*h) tip δ := by
  filter_upwards [eventually_all.mpr (chimed fb hc hD hv hf hh hr ha hd hB hv' ht hz n)]
    with i hi u hu X Y hch hx hy c
  exact hi c u hu X Y hch hx hy
end Fair

lemma chime_echo {d : Drum S I} {t : d.Tape B} (hd : d.Good r U t) (n : ℕ) :
    ∀ᶠ i in U.f, ∀ u, 0 < u → ∀ X Y : r.poses B i, r.Chime i b R a u X Y →
      r.Court B n i X → r.Court B n i Y →
      d.Echo t r i (D i) X Y (u*h) := by
  by_cases ht : t = []
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ h => (h ht).elim
  have hd := hd ht
  have hm := (Badges.mem_atSlot.mp hd.fast.1).1
  filter_upwards [aired fb hD hv' hm, eventually_all.mpr (hc.note hD hv' hd n),
    eventually_all.mpr (fun v : Bool => hv.spring_workers hf (hB hm) hh hr ha
      (tendsto_const_nhds (x := d.color v)))]
    with i air hc' hs u hu X Y hch hx hy _ j
  have hs := hs j (Drum.worker _)
  rw [← add_zero (0 : ℝ)] at hs
  exact hs.chord hu air (hc' j _ hx) (hc' j _ hy) ⟨hd.strict j,hd.spread j⟩
    rfl (hch.coarse ⟨_,j.2⟩ j)

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
