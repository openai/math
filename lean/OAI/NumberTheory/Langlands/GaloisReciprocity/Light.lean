module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Density
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rates
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Density after age rescaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Filter Topology

class Heating : Prop extends FitKit where
  reach (B : Base) [B.Valid] : AgeReach B.P
  excess (B : Base) [B.Valid] : Arith.Excess B.R

attribute [local instance] Heating.reach Heating.excess

variable {L : ℝ} {f : Fixture L} {v v' : Venue f} {t : Terrain} {σ : Roster}
variable {A B C : t.Frame L} {p : t.good} {d : ℝ}
variable {x : Film v σ t}

namespace Film.Hot

variable [Heating]

lemma active (h : x.Hot) : x.g.Active :=
  ⟨h, FitKit.array _ _ x.valid, inferInstance⟩

lemma face (h : x.Hot) {k} (e : PPTerm σ.V k) (A w d) :
    wt ((x.g.face A w).term e) = x.profile (.gen e) A d * (x.mass * A.val.mass) :=
  (h.active.toWarm.gen_rank h.active.fit A w 0 e).trans (x.rank ..)

lemma view (h : x.Hot) (p : t.good) {k} (e : PPTerm σ.Local k)
    (A w) {d} (hd : 0 < d) :
    wt (x.g.joint A w p 0 d e) =
      x.profile (.joint p e) A d * (d * (x.mass * A.val.mass)) := by
  rw [h.active.wt_len p.val]
  exact (h.active.toWarm.joint_len h.active.fit A w 0 p hd.le e).trans (x.len A p e hd)

lemma sheet (h : x.Hot) (p : t.good) {k} (e : PPTerm σ.Local k) (i A w) {d} (hd : 0 < d) :
    wt ((x.g.sheet p i A w 0 d).term e) =
      x.profile (.joint p (e.rename (Roster.lower i))) A d * (d * (x.mass * A.val.mass)) := by
  rw [Paint.sheet_term]
  exact h.view p _ _ _ hd

end Film.Hot

def Readout.size : Readout σ t → ℝ
  | .gen (a := k) _ => Fintype.card (Idx k)
  | .joint (a := k) _ _ => Fintype.card (Idx k)

namespace Film.Hot

variable [Heating]

lemma zero (h : x.Hot) (p : t.good) {k} (e : PPTerm σ.Local k) (A w) {d} (hd : 0 < d) :
    wt ((x.g.sheet p 0 A w 0 d).term e) =
      x.profile (.joint p e) A d * (d * (x.mass * A.val.mass)) := by
  rw [Paint.sheet_zero]
  exact h.view p e A w hd

omit [Heating] in
private lemma bounds_aux {D : Ac.{0}} [Abel D] [Calibrate D] {M : D}
    {z : Sb M} {r K d : ℝ} (hd : 0 < d) (t : Tidy M)
    (e : wt z = r*d) (k : wt (⊤ : Sb M) = K*d) : 0 ≤ r ∧ r ≤ K := by
  have lo := t.wt_nonneg z
  have hi := t.mono (le_top (a := z))
  rw [e] at lo hi
  rw [k] at hi
  exact ⟨nonneg_of_mul_nonneg_left lo hd, le_of_mul_le_mul_right hi hd⟩

lemma bounds (h : x.Hot) (e) (A) (hd : 0 < d) :
    0 ≤ x.profile e A d ∧ x.profile e A d ≤ e.size := by
  have pos := mul_pos x.pos A.val.mass_pos
  cases e with
  | @gen k e =>
    refine bounds_aux pos (x.g.face_clean A 0 k) (h.face e A 0 d) ?_
    calc
      _ = (x.T.array k).mult * A.val.mass := (h.active.fit k).rankS_top A 0
      _ = _ := by rw [ETape.array_mult,Readout.size,mul_assoc]
  | @joint p k e =>
    refine bounds_aux (mul_pos hd pos) (x.g.sheet_clean p 0 A 0 0 d k)
      (h.zero p e A 0 hd) ?_
    calc
      _ = d * ((x.T.array k).mult * A.val.mass) := (h.active.fit k).slot_weight p A 0 hd.le
      _ = _ := by rw [ETape.array_mult,Readout.size]; unfold Film.mass; ring

lemma split (h : x.Hot) (s : SplitFrame A B C) (hd : 0 < d) (e) :
    x.profile e A d * breadth A =
      x.profile e B d * breadth B + x.profile e C d * breadth C := by
  have pos := mul_pos x.pos A.val.pos
  unfold breadth
  cases e with
  | gen e =>
    apply mul_right_cancel₀ pos.ne'
    have eq := (h.active.face_patch s 0).weight e
    rw [h.face e _ _ d, h.face e _ _ d, h.face e _ _ d] at eq
    simp only [Box.mass, s.cage, s.dage] at eq
    linarith only [eq]
  | joint p e =>
    apply mul_right_cancel₀ (mul_pos hd pos).ne'
    have eq := (h.active.sheet_patch s p 0 0 hd.le).weight e
    rw [h.zero _ _ _ _ hd,h.zero _ _ _ _ hd,h.zero _ _ _ _ hd] at eq
    simp only [Box.mass,s.cage,s.dage] at eq
    linarith only [eq]

end Film.Hot

/-- Age-flattened, joint ranks invariant around pitch orbits. -/
structure Dawn (q : FilmScreen σ t L) : Prop where
  gen (I : AgeCanvas t L) {k} (e : PPTerm σ.V k) :
    ∃ c, ∀ a d, 0 < a → 0 < d → q (.gen e) (I.frame a) d = c
  joint (I : AgeCanvas t L) (p : t.good) {k} (e : PPTerm σ.Local k) :
    ∃ c, ∀ i a d, 0 < a → 0 < d →
      q (.joint p (e.rename (Roster.lower i))) ((I.pitch p i).frame a) d = c

open Terrain.Frame

lemma AgeCanvas.frame_shrink (I : AgeCanvas t L) {a z} (ha : 0 < a) (hz : 0 < z) :
    shrink (I.frame a) z hz = I.frame (z*a) := by
  refine frame_ext rfl ?_
  change z * (I.frame a).val.age = _
  rw [I.age ha, I.age (mul_pos hz ha)]

lemma Focus.dawn [Heating] {q : FilmScreen σ t L} (h : Focus x.profile q) (hx : x.Hot) :
    Dawn q := by
  obtain ⟨l,_,pos,h⟩ := h
  constructor
  · intro I k e
    obtain ⟨r,lim⟩ := hx.active.face_rate 0 I e
    refine ⟨r / (x.mass * I.band.len),fun a d ha hd => ?_⟩
    apply (eq_div_iff (mul_pos x.pos I.band.len_pos).ne').mpr
    apply tendsto_nhds_unique_of_eventuallyEq
      ((h (.gen e) (I.frame a) d hd).mul_const _) ((lim a ha).comp pos)
    apply Eventually.of_forall
    intro z
    have za := mul_pos z.property ha
    simp only [Function.comp_apply, I.frame_shrink ha, hx.face e _ _ (z.val * d), I.mass za]
    exact (eq_div_iff za.ne').mpr (by ring)
  · intro I p k e
    obtain ⟨r,lim⟩ := hx.active.sheet_rate p 0 I e
    refine ⟨r / (x.mass * I.band.len),fun i a d ha hd => ?_⟩
    apply (eq_div_iff (mul_pos x.pos I.band.len_pos).ne').mpr
    apply tendsto_nhds_unique_of_eventuallyEq
      ((h (.joint p _) ((I.pitch p i).frame a) d hd).mul_const _) ((lim i a d ha hd).comp pos)
    apply Eventually.of_forall
    intro z
    have za := mul_pos z.property ha
    have zd := mul_pos z.property hd
    simp only [Function.comp_apply, AgeCanvas.frame_shrink _ ha, hx.sheet _ _ _ _ _ zd,
      AgeCanvas.mass _ za, AgeCanvas.pitch_len]
    exact (eq_div_iff (mul_pos za zd).ne').mpr (by ring)

set_option backward.isDefEq.respectTransparency.types false in
lemma Roster.term_lower_zero {k} (e : PPTerm σ.Local k) :
    e.rename (Roster.lower 0) = e := by
  have h : @Roster.lower σ 0 = fun _ x => x := by funext k x; simp [Roster.lower]
  rw [h, PPTerm.rename_id]

namespace Dawn

variable {q : FilmScreen σ t L} {d' : ℝ} (h : Dawn q)
include h

lemma pitch (p : t.good) {k} (e : PPTerm σ.Local k)
    (i : ℤ) (band : B.val.band = A.val.band.shift (i * logPrime p))
    (hd : 0 < d) (hd' : 0 < d') :
    q (.joint p (e.rename (Roster.lower i))) B d' = q (.joint p e) A d := by
  obtain ⟨_,f⟩ := h.joint (canvas A) p e
  have h₁ := f 0 _ _ A.val.pos hd
  rw [AgeCanvas.pitch_zero, AgeCanvas.recover,Roster.term_lower_zero] at h₁
  have h₂ := f i _ _ B.val.pos hd'
  rw [show (canvas A).pitch p i = canvas B from AgeCanvas.ext band.symm, AgeCanvas.recover] at h₂
  exact h₂.trans h₁.symm

lemma band (e) (same : A.val.band = B.val.band) (hd : 0 < d) (hd' : 0 < d') :
    q e A d = q e B d' := by
  cases e with
  | gen e =>
    obtain ⟨_,f⟩ := h.gen (canvas A) e
    rw [←AgeCanvas.recover A, ←AgeCanvas.recover B, ← show canvas A = canvas B from AgeCanvas.ext same]
    exact (f _ _ A.val.pos hd).trans (f _ _ B.val.pos hd').symm
  | joint p e =>
    have := h.pitch (A := B) (B := A) p e 0 (by simpa using same) hd' hd
    rwa [Roster.term_lower_zero] at this

end Dawn

lemma Paint.Warm.joint_periodic {R : Arith} {P : PrimePlaces R} {T : ETape P L}
    {g : Paint σ t T} (h : g.Warm .full)
    (B w p) {a b} (ab : a ≤ b) {k} (e : PPTerm σ.Local k) :
    g.joint B w p a b (e.rename (Roster.lower t.N)) = g.joint B w p a b e := by
  unfold Paint.joint
  rw [PPTerm.eval_rename]
  congr 1
  funext k x
  have q := (h.for_ink p x.2).periodic (x.1-t.N) (B := B) (w := w) trivial ab
  rw [sub_add_cancel] at q
  exact q.symm

lemma Dawn.beams [Heating] (h : Dawn x.profile) (hx : x.Hot) : Beams x.profile := by
  constructor
  · intro e
    exact {
      nonneg := fun _ _ pos => (hx.bounds _ _ pos).1
      bdd := ⟨e.size, fun _ _ pos => (hx.bounds _ _ pos).2⟩
      band := fun eq => h.band e eq
      split := fun s pos => hx.split s pos _
    }
  · intro p
    refine ⟨t.N * logPrime p, mul_pos (by exact_mod_cast t.N_pos) (logPrime_pos _), ?_⟩
    intro k e B d pos z
    have hz : (slide B (z + t.N * logPrime p)).val.band =
        (slide B z).val.band.shift (((t.N:ℤ):ℝ) * logPrime p) := by
      push_cast
      exact B.val.band.shift_add ..
    have eq := h.pitch p e t.N hz pos pos
    rw [Film.profile, hx.joint_periodic _ _ _ pos.le] at eq
    exact eq

theorem Sparks.proved [Heating] : Sparks f t := by
  intro _ _ _ _ _ hx hy h
  exact (h.dawn hx).beams hy

lemma StillAll.focus {q : FilmScreen σ t L} (h : StillAll q) : Focus q q := by
  let k : ℝ → Shrinker := fun z => ⟨if 0 < z then z else 1, by split <;> positivity⟩
  let l := 𝓝[>] (0:ℝ)
  refine ⟨map k l, inferInstance, tendsto_map'_iff.mpr ?_, ?_⟩
  · exact tendsto_id.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (ite_eq_left (show 0 < z from hz)).symm)
  · intro e B d pos
    exact tendsto_const_nhds.congr' (.of_forall fun z =>
      h e B _ d _ pos (mul_pos z.property pos))

end OAI.NumberTheory.Langlands.GaloisReciprocity
