module

import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterUnits
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TapBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open Filter Topology
open Compression TemperatureCalibration
open scoped Alphabet

variable [Digit] {A : Type} [Alphabet A] {K : Type} {f : A → K}

variable [InterpolationSystem] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  [NegligiblePermutation] {n : ℕ} {l u : ℝ}

local notation "B" => F.sites n
local notation "PA" => F.page n A
local notation "R" => F.skein

private lemma more_core {P Q : Cuts (B).scale A} {p q : ℝ}
    (r : Rate P p) (s : Rate Q q)
    (h : ∀ i, Refines (P i).key (Q i).key) (k : l ≤ u) :
    Expands l ((R).sample Q (F.k*l) (F.k*l) (F.k*u))
      ((R).sample P (F.k*l) (F.k*l) (F.k*u)) := by
  choose D split alpha relates using fun i => (P i).split (Q i) (h i)
  let M := post F.C.mood D
  have cm : Cal B M (p-q) := (key_cal r).tail (key_cal s) split
  let e (i) : Key Q i × (M i × Tail P i) ≃ PA i :=
    (Equiv.prodAssoc ..).symm.trans (((split i).symm.prodCongr (Equiv.refl _)).trans (out P i))
  have he (i) (a) : (Q i).key (e i a) = a.1 := by
    rw [← relates i (e i a)]
    change (split i ((P i).key ((P i).join _ _))).1 = a.1
    erw [Cut.key_join]
    exact congrArg Prod.fst ((split i).apply_symm_apply (a.1, a.2.1))
  rw [sample_via R s (cm.neat.pair (tail_cal r).neat) e he le_rfl (F.k_mono k),
    ← (R).pack_heat cm.neat (tail_cal r).neat le_rfl,
    sample, heat_merge R (T := Key P) (key_cal s).neat cm.neat
      (fun i => (split i).symm) (F.k_mono k)]
  have a := Expands.bulb ((key_cal s).neat.warm F.allows_digit) le_rfl le_rfl k le_rfl
  have b := Expands.bulb (cm.neat.warm F.allows_digit) le_rfl le_rfl le_rfl k
  have c := Expands.bulb ((tail_cal r).neat.warm F.allows_digit)
    (l := l) le_rfl le_rfl le_rfl le_rfl
  convert! (a.pack (b.pack c)).perm e using 1
  simp only [bulb,ThermalInput.skein,Dome.heat_eq]
  state_circuit
  hatch!
  intros; rfl

private lemma more {P Q : Cuts (B).scale A} {p q : ℝ}
    (r : Rate P p) (s : Rate Q q) (h : Nested P Q) (k : l ≤ u) :
    Expands l ((R).sample Q (F.k*l) (F.k*l) (F.k*u))
      ((R).sample P (F.k*l) (F.k*l) (F.k*u)) := by
  obtain ⟨σ,h,o⟩ := h
  let Q' : Cuts (B).scale A := fun i => (Q i).pre (σ i)
  have t : Rate Q' q := s
  rw [← sample_eq R t s ⟨σ,(fun _ => .refl _),o⟩ le_rfl (F.k_mono k)]
  exact more_core r t h k

section
omit [InterpolationSystem] [NegligiblePermutation]
variable {ι : Type} {S : Scale ι} {P Q : Cuts S A}

private lemma compatible_excess [NeBot S.base]
    {a : ℝ} (pr : Rate P a) (hr : Recovers P f) (q : Recipe Q f) :
    ∃ D, Rate D a ∧ Nested D P ∧ Nested D Q := by
  obtain ⟨d,hd⟩ := hr
  have pc : Tendsto (fun i =>
      (unif _).CE (words f (S.length i)) (P i).key / S.length i) S.base (𝓝 0) := by
    have k := ((S.slope (width A)).mul hd).add
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp S.large)
    rw [mul_zero, add_zero] at k
    refine squeeze_zero (fun _ => div_nonneg (Law.CE_nonneg ..) (Nat.cast_nonneg _))
      (fun i => ?_) k
    rw [← width_word, div_mul_eq_mul_div, Function.comp_apply, ← add_div]
    exact div_le_div_of_nonneg_right ((P i).ceil_le _ _) (Nat.cast_nonneg _)
  have h : shannon f ≤ a := by
    have t := pc.add pr
    rw [zero_add] at t
    refine le_of_tendsto_of_tendsto' (S.slope (shannon f)) t fun i => ?_
    rw [← shannon_words, ← (P i).key_shannon, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [shannon,shannon, ← Law.H_pair, Law.H_pair_comm, Law.H_pair]
    exact le_add_of_nonneg_left (Law.CE_nonneg ..)
  let z := fun i => (P i).key ⊔ᵣ (Q i).key
  let r := fun i => max (width (P i).K) (width (Q i).K)
  have hl : Tendsto (fun i => loss (z i) (r i) / S.length i) S.base (𝓝 0) := by
    have l := (pc.add q.ceil).add
      (Filter.Tendsto.sub q.rate (S.slope (shannon f)))
    rw [add_zero, sub_self, add_zero] at l
    refine squeeze_zero (fun i => div_nonneg (loss_nonneg _ _) (Nat.cast_nonneg (S.length i))) ?_ l

    intro i
    rw [← shannon_words, ← sub_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right ((P i).loss_joint (Q i) (words_mono (.refl f) (S.length i)))
      (Nat.cast_nonneg (S.length i))
  have hs := Tendsto.max pr q.rate
  simp_rw [max_div_div_right (Nat.cast_nonneg _), max_eq_left h] at hs
  obtain ⟨D,rate,err,size⟩ := compress_words z r a
    (fun i => le_max_of_le_left (width_nonneg _))
    (fun i => max_le (P i).width_key_le (Q i).width_key_le)
    hl hs
  refine ⟨D,rate,?_,?_⟩
  · refine nested_of_error ?_ (fun i => le_trans (le_max_left ..) (size i))
    exact squeeze_zero (fun _ => Cut.error_nonneg _ _) (fun i => (D i).error_mono .fst) err
  · refine nested_of_error ?_ (fun i => le_trans (le_max_right ..) (size i))
    exact squeeze_zero (fun _ => Cut.error_nonneg _ _) (fun i => (D i).error_mono .snd) err

end

omit [Alphabet A] [InterpolationSystem] [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation] in
private lemma rate_exists (P : Cuts (B).scale A) : ∃ a, Rate P a := by
  let v i := width (P i).K / (B).length i
  have k : Set.Icc 0 (width A) ∈ F.b.U.map v := by
    apply Ultrafilter.mem_map.mpr
    refine ((B).large.eventually (eventually_gt_atTop 0)).mono fun i hi => ?_
    refine ⟨div_nonneg (width_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [show v i = _ from rfl,
      div_le_iff₀' (by exact_mod_cast hi : (0:ℝ) < (B).length i), ← width_word]
    exact (P i).width_key_le
  obtain ⟨a,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr k)
  exact ⟨a,h⟩

private lemma expanded_meter {P : Cuts (B).scale A} (h : Recovers P f) (k : l ≤ u) :
    Expands l (F.meter n f l l u) ((R).sample P (F.k*l) (F.k*l) (F.k*u)) := by
  obtain ⟨a,r⟩ := rate_exists P
  have : NeBot (B).scale.base := F.b.U.neBot
  obtain ⟨D,s,t,z⟩ := compatible_excess r h (code_book B f).recipe
  rw [← sample_eq R s r t le_rfl (F.k_mono k)]
  exact more s (code_book _ _).rate z k

omit [InterpolationSystem] [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation] in
lemma recovers_iff (P : Cuts (B).scale A) :
    Recovers P f ↔
      ∃ d : ∀ i, Key P i → (Site F n i → K),
        Agree (stackKey F n f)
          (fun i v => d i ((out P i).symm v).1) := by
  rw [Recovers]
  refine exists_congr fun d => ?_
  rw [Agree]
  refine tendsto_congr' (.of_forall fun i => ?_)
  dsimp only
  rw [prob_unif,OAI.NumberTheory.Transcendence.Schanuel.Presentation.Frame.dim,← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquiv (.refl _) (fun _ => ne_comm))

/-- Mixed-bottom expansion hedge. -/
lemma Reads.comparison {x : Dome F.C F.Bin PA}
    (h : Reads l u x (stackKey F n f)) (k : l ≤ u) :
    ∃ y : Dome F.C F.Bin PA,
      Expands l (F.meter n f l l u) y ∧ Expands l y x := by
  obtain ⟨X,Y,e,a,b,p,q,rfl,d,c⟩ := h
  have w : (X ◇ Y).Neat := ((B).neat_row A).equiv (fun i => (e i).symm)
  let := w.fst.alpha
  let := w.snd.alpha
  let P : Cuts (B).scale A := fun i => ⟨X i,Y i,(e i).symm⟩
  have h : Recovers P f := (recovers_iff P).mpr ⟨d,c⟩
  refine ⟨_,expanded_meter h k,?_⟩
  have r := Dome.run_ghz F.C F.Bin (X := X) (Y := Key P) (fun _ => Equiv.refl _) p.warm (F.k*l) (F.k*u)
  have s := Dome.run_ghz F.C F.Bin (X := Y) (Y := Tail P) (fun _ => Equiv.refl _)
    q.warm (F.k*l) (F.k*l)
  rw [sample,ThermalInput.skein,Dome.heat_eq, ←r, ←s]
  convert! ((p.expands k).pack (q.expands le_rfl)).perm e using 1
  unfold bulb
  state_circuit
  hatch!
  intros; rfl

/-! Canonical readings and entropy bounds -/

lemma reads_meter {b : ℝ} (h : b ≤ l) (_k : l ≤ u) (f : A → K) :
    Reads l u (F.meter n f b l u) (stackKey F n f) :=
  let c := code_book B f
  ⟨_,_,out (book B f),_,_,
    Lit.bulb ((key_cal c.rate).neat.warm F.allows_digit) h le_rfl,
    Lit.bulb ((tail_cal c.rate).neat.warm F.allows_digit) h le_rfl,
    rfl, (recovers_iff _).mp c.recovers⟩

omit [NegligiblePermutation] in
lemma shows_press (f : A → K) (l u : ℝ) :
    Shows l (press n f l u) (stackKey F n f) :=
  let c := code_book B f
  ⟨_,_,out (book B f),_,_,
    Lit.bulb ((key_cal c.rate).neat.warm F.allows_digit) le_rfl le_rfl,
    trivial, rfl, (recovers_iff _).mp c.recovers⟩

lemma dist_press (f : A → K) (l u : ℝ) :
    dist (quantumWire F n A u) (press n f l u) =
      √2 * |u - l| * √(shannon f) * F.unit n := by
  have c := code_book B f
  have e : press n f u u = quantumWire F n A u :=
    (R).sample_diag c.rate (show F.k*u ≤ F.k*u from le_rfl)
  have k := key_cal c.rate
  have := F.unit_pos n
  rw [← e,press,press]
  rw [dist_run,dist_pack_right, ← sq_eq_sq₀ dist_nonneg (by positivity),
    diagonalTap,diagonalTap,bulb,bulb,Dome.dist_ghz_sq F.C F.Bin (k.neat.warm F.allows_digit) le_rfl le_rfl,
    k.rate.rate, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    sq_abs, Real.sq_sqrt (shannon_nonneg f), F.unit_sq, show (B).v = 2^n from rfl]
  ring

lemma shows_refined {L : Type} {b : ℝ} (h : b ≤ l) (k : l ≤ u)
    (s : A → K) (g : A → L) :
    Shows u (F.meter n (fun a => (s a, g a)) b l u) (stackKey F n g) :=
  ((reads_meter (F:=F) (n:=n) h k (fun a => (s a, g a))).shows k).map (fun _ v j => (v j).2)

lemma dist_meter_refined {L : Type} {b : ℝ} (h : b ≤ l) (k : l ≤ u)
    (s : A → K) (g : A → L) :
    dist (F.meter n s b l u) (F.meter n (fun a => (s a, g a)) b l u) =
      (u - l) * √((unif A).CE g s) * F.unit n := by
  have e : shannon (fun a => (s a,g a)) - shannon s = (unif A).CE g s := by
    change (unif A).H (s ⊔ᵣ g) - (unif A).H s = _
    rw [Law.H_pair_comm, Law.H_pair, add_sub_cancel_right]
  have := sub_nonneg.mpr k
  have := F.unit_pos n
  rw [dist_comm,
    ← sq_eq_sq₀ dist_nonneg (by positivity),
    mul_pow,mul_pow,
    Real.sq_sqrt (Law.CE_nonneg ..),
    F.dist_meter_sq n .fst h k h k,e]
  ring

variable [PreservesMeans]

lemma streams : Streams (F := F) n A where
  reads h k _ f := reads_meter h k f
  pressed l u _ f := ⟨shows_press f l u, dist_press f l u⟩
  refined h k _ _ s g := ⟨shows_refined h k s g,dist_meter_refined h k s g⟩
  ghost x l u t _ g p dep h := by
    refine (fare_le _ (x ⊠ press n g l u) _).trans ?_
    rw [dist_pack_left, dist_press]
    refine add_le_add_left ((t.prepend (shows_press g l u)).bill ?_ h) _
    rintro i ⟨z,v⟩ ⟨y,w⟩ eq
    change (z, _) = (y, _) at eq
    obtain ⟨rfl,k⟩ := Prod.mk.inj eq
    exact dep _ _ _ _ k
  label w x l u le _ _ s r f p dep h := by
    obtain ⟨_,a,b⟩ := r.comparison le
    refine (b.antitone w _ h).trans ((a.antitone w _ h).trans ?_)
    refine (fare_le _ (F.meter n (fun v => (s v,f v)) l l u ⊠ diagonalTap _ u) _).trans ?_
    rw [dist_pack_right,dist_meter_refined le_rfl le]
    exact add_le_add_left ((shows_refined le_rfl le s f).fare w dep h) _

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
