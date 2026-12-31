module

import OAI.NumberTheory.Langlands.Profile.ColoredMass
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Leaf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.EvalSlot
import OAI.NumberTheory.Langlands.Prism.LossStep

/-!
# A bunch of leaves, giving a patch and an aggregate hull
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands Langlands


open _root_.Finset Langlands.ArithmeticIntersections Price
open scoped Classical

variable {p : Nat.Primes} {F : GField} {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]
  {Z I : Type}

namespace Port

structure Captures (P : Port p F ι W) (v : FinPlace F)
    [Fintype I] (f : I → Profile F.G) : Prop where
  proper : P.a.H.Proper (P.slot ∘ f)
  loss : P.a.H.loss (P.slot ∘ f) = crossSum v f
  deep (y : ℝ) : ∃ w : PosReal, y ≤ w.val ∧
    P.a.H.deficit w (P.slot ∘ f) = P.a.H.loss (P.slot ∘ f)

structure Priced (P : Port p F ι W) (v : FinPlace F) : Prop where
  eq : v.p = p
  rules : OverlapRules v
  mono : Monotone P.slot
  rank {f : Profile F.G} : f.mass ≤ P.w → rk (P.slot f) = f.mass
  capture {I : Type} [Fintype I] {f : I → Profile F.G} : FitsTuple P.w f → P.Captures v f
  cluster (w : PosReal) : ClusterAt P.w 0 w.val ((P.a.H.rect w) ∘ P.slot) v

end Port

/-- Parameters common to a bunch of leaves. -/
structure Bunch where
  x : ℝ
  amp : ℝ
  row : ℝ



namespace Bunch

variable (k : Bunch) (v : FinPlace F) (c : I → Leaf F Z)

def rod (p : Nat.Primes) := k.amp * scale p k.x
def rel (i j : I) := Leaf.d v (c i) (c j) / scale v.p k.x

def patch : Patch F Z I where
  x := k.x
  amp := k.amp
  g i := (c i).g
  tag i := (c i).tag
  d := k.rel v c
  δ := k.row

variable [Fintype I]

/-- Uniform bunch; common internal row sum. -/
structure Tied : Prop where
  nonempty : Nonempty I
  x i : (c i).x = k.x
  amp i : (c i).amp = k.amp
  internal i : ∑ j, k.rel v c i j = k.row

def width (I : Type) [Fintype I] := (Fintype.card I : ℝ) * k.amp

omit [Fintype I] in
lemma rel_eq (i j) : Leaf.d v (c i) (c j) = scale v.p k.x * k.rel v c i j :=
  (mul_div_cancel₀ _ (scale_pos ..).ne').symm

omit [Fintype I] in
lemma rel_nonneg (i j) : 0 ≤ k.rel v c i j :=
  div_nonneg (contact_nonneg ..) (scale_pos ..).le

variable {k v c}

namespace Tied

variable (h : k.Tied v c)
include h

lemma count : 0 < (Fintype.card I : ℝ) := by
  have := h.nonempty
  exact_mod_cast Fintype.card_pos

lemma width : ∑ i, (c i).amp = k.width I := by simp [h.amp,Bunch.width]

lemma rod (p : Nat.Primes) (i : I) : (c i).rod p = k.rod p := by
  rw [Leaf.rod,h.amp,h.x,Bunch.rod]

lemma inside (i : I) :
    ∑ j, Leaf.d v (c i) (c j) * (c j).amp = k.rod v.p * k.row := by
  rw [← h.internal i,mul_sum]
  exact sum_congr rfl fun j _ => by rw [k.rel_eq,h.amp,Bunch.rod]; ring

lemma rail (l : ℝ) (i : I) :
    (k.patch v c).rail l i = (c i).leg l := by
  ext z
  simp [Leaf.leg,h.x,h.amp,Patch.rail,patch]

lemma row : 0 ≤ k.row := by
  rw [← h.internal h.nonempty.some]
  exact sum_nonneg fun _ _ => k.rel_nonneg ..

variable {l : ℝ}

lemma pos (hc : Leaf.Combed v c l) : 0 < k.amp :=
  (hc.pos _).trans_eq (h.amp h.nonempty.some)

lemma wide {Q w} (hc : Leaf.Fits v c l Q w) :
    (k.patch v c).u l * Q < w := by
  apply lt_of_le_of_lt _ hc.wide
  change k.amp * grain F l * Q ≤ _
  rw [mul_comm k.amp,mul_assoc,← h.amp h.nonempty.some]
  exact mul_le_mul_of_nonneg_left (hc.one _) (grain_pos F hc.len).le

lemma injective (hc : Leaf.Combed v c l) :
    Function.Injective (fun i => (c i).g) :=
  fun i j => hc.inj i j ((h.x i).trans (h.x j).symm)

end Tied

end Bunch


namespace Port

variable (P : Port p F ι W) (k : Bunch) (v : FinPlace F)
  (c : I → Leaf F (Marker.Tag ι W))

abbrev row (l : ℝ) := P.boat (k.patch v c) l

variable {P k v c} [Fintype I] {l Q : ℝ}

lemma rail_eq (h : k.Tied v c) (P : Port p F ι W) (l : ℝ) (i : I) (z : ℝ) :
    (P.row k v c l).rail i z = P.slot ((c i).leg l z) :=
  congrArg P.slot (congrFun (h.rail l i) z)

namespace Priced

variable (ph : P.Priced v) (h : k.Tied v c) (hc : Leaf.Fits v c l Q P.w)

include ph h hc

lemma seq_mono (i : I) : Monotone ((P.row k v c l).rail i) := by
  intro s t e
  rw [rail_eq h,rail_eq h]
  exact ph.mono ((c i).leg_mono _ (hc.pos i).le e)

lemma rail (i : I) :
    Rail ((P.row k v c l).rail i) Q (k.amp * grain F l) := by
  refine ⟨(ph.seq_mono h hc i).monotoneOn _,fun {z} hz => ?_⟩
  rw [rail_eq h, ph.rank, Leaf.leg_mass _ hc.len.le (hc.pos i).le hz.1,h.amp]
  · ring
  exact (hc.tuple_le (fun _ => z) (fun _ => hz.2)).single_mass i

omit hc


lemma balance {T : ℝ} (hc' : Leaf.Fits v c l (3*T) P.w) (y : ℝ) :
    ∃ w, (P.row k v c l).Balanced (ratio l) T w ∧ y ≤ w.val := by
  have ha := h.pos hc'.toCombed
  have hx := ph.capture hc'.tuple
  obtain ⟨w,wy,hw⟩ := hx.deep y
  refine ⟨w,⟨mul_pos ha (scale_pos ..),mul_pos ha (grain_pos F hc'.len),
    by linarith [hc'.nn],ratio_ge hc'.len,h.row,k.rel_nonneg v c,?_,h.internal,
    ph.rail h hc',ph.seq_mono h hc',?_⟩,wy⟩
  · intro i j
    change contact .. / _ = contact .. / _
    rw [contact_comm]
  intro f hf
  let g i := (c i).leg l (f i)
  have fg := ph.capture (hc'.tuple_le f (fun i => (hf i).2))
  simp_rw [rail_eq h]
  have dec := hx.proper.deficit_eq (x := P.slot ∘ g)
    (fun i => ph.mono ((c i).leg_mono _ (hc'.pos i).le (hf i).2)) hw
  have he : w * waste (fun i => P.a.H.rect w (P.slot ((c i).leg l (f i)))) =
      crossSum v g := by
    rw [← fg.loss, ← dec, Prism.deficit, Prism.added, fg.proper.indep.rk_iSup]
    simp_rw [waste,Prism.rk_rect]
    rfl

  rw [he,hc'.cost ph.rules _ (fun i => (hf i).1)]
  change _ = k.amp * grain F l * (k.amp * scale p k.x) * ratio l *
    ∑ i, ∑ j, k.rel v c i j * f i * f j
  rw [← ph.eq]
  simp_rw [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.amp,h.amp,k.rel_eq]; ring

end Priced
end Port


namespace Bunch

variable (k : Bunch) (c : I → Leaf F Z)

def colors := Set.range (fun i => (c i).g)

variable [Fintype I]

def body (l t : ℝ) : Profile F.G :=
  Profile.colored k.x (k.x+l) (colors c) (t / Fintype.card I)

lemma body_mono (l : ℝ) : Monotone (k.body c l) := by
  intro s t he z
  simp only [body, Profile.colored, Profile.coe_bar]
  exact Set.indicator_le_indicator (max_le_max
    (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)) le_rfl)

variable {k c} {v : FinPlace F} {l : ℝ}

lemma Tied.card (h : k.Tied v c) (hc : Leaf.Combed v c l) :
    (colors c).ncard = Fintype.card I := by
  rw [colors,Set.ncard_range_of_injective (h.injective hc),Nat.card_eq_fintype_card]

lemma Tied.mass (h : k.Tied v c) (hc : Leaf.Combed v c l) {t} (ht : 0 ≤ t) :
    (k.body c l t).mass = grain F l * t := by
  rw [body,Profile.mass_colored,h.card hc,F.card_G,grain,add_sub_cancel_left,max_eq_left hc.len.le,
    max_eq_left (div_nonneg ht (Nat.cast_nonneg _))]
  have := h.count
  field_simp


lemma Tied.leg_le (h : k.Tied v c) (i : I) (l z : ℝ) :
    (c i).leg l z ≤ k.body c l (k.width I * z) := by
  rw [Leaf.leg,h.x,h.amp,Price.leg,body,Bunch.width,mul_assoc,mul_div_cancel_left₀ _ h.count.ne']
  intro r
  by_cases hr : r ∈ TimeGroup.rect k.x (k.x+l) {(c i).g}
  · have hc : r ∈ TimeGroup.rect k.x (k.x+l) (colors c) :=
      ⟨hr.1,i, Eq.symm hr.2⟩
    simp [Profile.colored,Profile.bar_mem _ _ hr,Profile.bar_mem _ _ hc]
  simpa only [Profile.colored,Profile.bar_notMem _ _ hr] using
    (Profile.colored k.x (k.x+l) (colors c) (k.amp*z)).nonneg_apply r

def box (k : Bunch) (I : Type) [Fintype I] {l t : ℝ} (hl : 0 < l)
    (ha : 0 < t / Fintype.card I) : Box l where
  band := ⟨k.x,k.x+l,lt_add_of_pos_right _ hl,by simp⟩
  age := t / Fintype.card I
  pos := ha

lemma Tied.box_eq (h : k.Tied v c) (hc : Leaf.Combed v c l)
    {t : ℝ} (ha : 0 < t / Fintype.card I) :
    (k.box I hc.len ha).age * (colors c).ncard = t := by
  rw [box,h.card hc]; exact div_mul_cancel₀ _ h.count.ne'

end Bunch

namespace Port

variable [Fintype I] (P : Port p F ι W)

def hull (k : Bunch) (c : I → Leaf F Z) (l t : ℝ) := P.slot (k.body c l t)

namespace Priced
variable {P} {k : Bunch} {c : I → Leaf F Z} {v : FinPlace F} {l Q C : ℝ}
  (ph : P.Priced v)

lemma body_fits (h : k.Tied v c) (hc : Leaf.Combed v c l)
    (wc : grain F l * C ≤ P.w) {t} (ht : t ∈ Set.Icc 0 C) :
    (k.body c l t).mass ≤ P.w :=
  (h.mass hc ht.1).trans_le
    ((mul_le_mul_of_nonneg_left ht.2 (grain_pos F hc.len).le).trans wc)

include ph

lemma hull_rail (h : k.Tied v c) (hc : Leaf.Combed v c l)
    (wc : grain F l * C ≤ P.w) : Rail (P.hull k c l) C (grain F l) where
  mono := (ph.mono.comp (k.body_mono c l)).monotoneOn _
  rank ht := (ph.rank (body_fits h hc wc ht)).trans (h.mass hc ht.1)

lemma hull_eq {s : I → Leaf F (Marker.Tag ι W)} (h : k.Tied v s)
    (hc : Leaf.Fits v s l Q P.w) {z} (hz : z ∈ Set.Icc 0 Q) :
    (⨆ i, (P.row k v s l).rail i z) = P.hull k s l (k.width I * z) := by
  simp_rw [rail_eq h]
  refine eq_of_le_of_rk_ge (iSup_le fun i => ph.mono (h.leg_le i l z)) ?_
  have ht : k.width I * z ∈ Set.Icc 0 (Leaf.capacity s Q) := by
    rw [← h.width]
    exact ⟨mul_nonneg hc.width hz.1,mul_le_mul_of_nonneg_left hz.2 hc.width⟩
  rw [(ph.hull_rail h hc.toCombed hc.wide.le).rank ht]
  have hx := hc.tuple_le (fun _ => z) (fun _ => hz.2)
  change _ ≤ rk (⨆ i, (P.slot ∘ fun i => (s i).leg l z) i)
  rw [(ph.capture hx).proper.indep.rk_iSup, ← h.width,sum_mul,mul_sum]
  exact sum_le_sum fun i _ =>
    ((ph.rank (hx.single_mass i)).trans ((s i).leg_mass hc.len.le (hc.pos i).le hz.1)).ge


variable {J : Type} [Fintype J]

lemma cross {k' : Bunch} {c' : J → Leaf F Z}
    (h : k.Tied v c) (hc : Leaf.Combed v c l)
    (h' : k'.Tied v c') (hc' : Leaf.Combed v c' l) (wc : grain F l * C ≤ P.w)
    (step : ∃ j : ℤ, k'.x = k.x + j * logPrime v.p) {d : ℝ}
    (hd : ∀ i j, (c i).point ≠ (c' j).point → d ≤ Leaf.d v (c i) (c' j)) :
    Pressure.Cross P.a.H (P.hull k c l) (P.hull k' c' l) C d := by
  intro s t hs st ht w hw
  obtain rfl|hs' := hs.eq_or_lt
  · have h0 := (ph.hull_rail h hc wc).rank (s := 0) ⟨le_rfl,st.trans ht⟩
    exact eq_of_le_of_rk_ge (x := ⊥) bot_le (by rw [Prism.rk_rect,h0,mul_zero,rk_bot])
      |>.symm.trans_le bot_le
  obtain ⟨j,e⟩ := step
  have a := div_pos hs' h.count
  have a' := div_pos (hs'.trans_le st) h'.count
  refine (ph.cluster w).cluster (B := k.box I hc.len a) (C := k'.box J hc'.len a')
    (s := Bunch.colors c) (t := Bunch.colors c') (j := j)
    ⟨?_,?_,?_⟩ ?_ ?_ ?_
  · simp [FBand.le_iff,Bunch.box,e,add_right_comm]
  · rwa [h.box_eq hc,h'.box_eq hc']
  · rintro _ ⟨i,rfl⟩ _ ⟨m,rfl⟩ ne
    have ee : (c' m).x = (c i).x + j * logPrime v.p := by rw [h.x,h'.x,e]
    have deep := hd i m (by
      intro he
      have ex : (c i).x = (c' m).x := congrArg (fun p => p.1.toAdd) he
      rcases ne with j0|ng
      · exact j0 (int_mul_unique (logP_pos _) ee (by simpa using ex.symm))
      exact ng (congrArg Prod.snd he))
    have eq : Leaf.d v (c i) (c' m) =
        Real.exp (c i).x * coeff v j (c i).g (c' m).g := contact_eq ee
    rw [eq,h.x] at deep
    rw [sub_zero,h.box_eq hc,h'.box_eq hc']
    exact hw.trans ((mul_comm ..).trans_le
      (mul_le_mul_of_nonneg_left deep (sub_nonneg.mpr st)))
  · simpa [Bunch.box,FBand.len] using hc.short
  · exact body_fits h hc wc ⟨hs,st.trans ht⟩
  · exact body_fits h' hc' wc ⟨hs.trans st,ht⟩

end Priced
end Port
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
