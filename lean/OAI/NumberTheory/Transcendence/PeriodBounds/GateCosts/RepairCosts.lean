module

import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.KnotRepair
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Marker
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MatrixTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MeanSquareCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.OrbitProof

/-!
# Repair pricing
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

namespace Repair
open ThetaGates
open scoped BigOperators

variable [InterpolationSystem] [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] {n : ℕ} {D : ℝ}
  {l : Level}

local notation "page(" A ")" => Dome F.C F.Bin (F.page n A)

section
variable {X Q : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Q] [DecidableEq Q] [Nonempty Q]

omit [Fact (FlagTests.FlagTemplateLaws F.C)] in
lemma paid_site {x : page(X)} {y : page(Q)} (p : X → ComplexGL Q) (r : ℝ) :
    Paid x y (fun z => p (letter z).2) r ↔
      dist (travel p (run (F.zipG n X Q) (x ⊠ y))) (run (F.zipG n X Q) (x ⊠ y)) ≤ r * F.unit n := by
  refine ⟨fun h => (Paid.array (g := fun _ => p) h).le, fun h => ?_⟩
  rw [Paid]
  unfold letter
  rw [mail_label (fun _ => p)]
  have v : Voucher _ (wind F n fun _ => block p) _ :=
    (show Voucher (run (F.zipG n X Q) (x ⊠ y)) _ _ from ⟨floats_wind ..,h⟩)
  rw [← run_inv (F.zipG n X Q) (x ⊠ y)]
  exact v.wire _

omit [InterpolationSystem] [Digit] [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] in
lemma sq_budget {d r : ℝ} (hr : 0 ≤ r) (hd : d^2 ≤ (r * F.k)^2) :
    √(2^n) * d ≤ 2*r * F.unit n := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (F.unit_pos _).le)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow (2*r), ThermalInput.unit_sq]
  nlinarith only [mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 2^n by positivity),
    mul_nonneg (show (0:ℝ) ≤ 2^n by positivity) (sq_nonneg (r * F.k))]

lemma reader_ok [PreservesMeans] [F.MatchedTemperature] {b t u : ℝ} (h : b ≤ u) (k : u ≤ t)
    {p : X → ComplexGL Q} {r : ℝ} (hr : 0 ≤ r)
    (w : Tab (fun x => (p x).val) ((r * F.k)^2)) :
    Paid (F.flask n X b t) (quantumWire F n Q u) (fun z => p (letter z).2) (2*r) := by
  rw [paid_site]
  have d := sd_sq_tab w
  rw [sd_pitch_blocks] at d
  exact ((reader_tuned h k).fare ThermalInput.MatchedTemperature.charge p).trans_le (sq_budget hr d)

end

section
variable {g k : l.Cloud} {r s : ℝ}

omit [InterpolationSystem] [Digit] in
lemma gates : IsUnit g ↔ ∃ p, Valid l g p :=
  ⟨fun u => ⟨unitsOrOne g,shroudAll_val u⟩, fun ⟨p,h⟩ => Pi.isUnit_iff.mpr (fun f => h f ▸ (p f).isUnit)⟩

omit [InterpolationSystem] [Digit] in
lemma Valid.unique {p q} (hp : Valid l g p) (hq : Valid l g q) : p = q :=
  funext fun f => Units.ext ((hp f).trans (hq f).symm)

omit [InterpolationSystem] [Digit] in
lemma Valid.mul {p q} (hp : Valid l g p) (hq : Valid l k q) : Valid l (g*k) (p*q) :=
  fun f => by rw [Pi.mul_apply,Units.val_mul,hp,hq];rfl

variable {x y : Dome F.C F.Bin (F.page n (l.F × l.Wire))}

omit [Fact (FlagTests.FlagTemplateLaws F.C)] in
lemma Cost.of {p} (hp : Valid l g p)
    (h : dist (travel p x) x ≤ r * F.unit n) : Cost l F n x g r :=
  ⟨gates.mpr ⟨p,hp⟩,fun _ q => hp.unique q ▸ h⟩

omit [Fact (FlagTests.FlagTemplateLaws F.C)] in
lemma Cost.raise (h : Cost l F n x g r) (p : r ≤ s) : Cost l F n x g s :=
  ⟨h.unit,fun _ q => (h.cost _ q).trans (mul_le_mul_of_nonneg_right p (F.unit_pos _).le)⟩

omit [Fact (FlagTests.FlagTemplateLaws F.C)] in
lemma Cost.push (h : Cost l F n x g r) (d : dist y x ≤ s * F.unit n) :
    Cost l F n y g (r+2*s) := by
  refine ⟨h.unit,fun p hp => (dist_triangle4 _ (travel p x) x _).trans ?_⟩
  exact (add_le_add (add_le_add ((dist_run _ y x).trans_le d) (h.cost _ hp)) ((dist_comm ..).trans_le d)).trans
    (le_of_eq (by ring))

lemma Toll.raise (h : Toll l F n D g r) (p : r ≤ s) : Toll l F n D g s := Cost.raise h p

lemma Toll.unit (h : Toll l F n D g r) : IsUnit g := Cost.unit h

lemma Toll.fee (h : Toll l F n D g r) {p} (hp : Valid l g p) :
    dist (travel p (input l F n D)) (input l F n D) ≤ r * F.unit n := Cost.cost h p hp

lemma Toll.one : Toll l F n D 1 0 :=
  Cost.of (p := 1) (fun _ => rfl) (by rw [travel_one,dist_self,zero_mul])

lemma Toll.mul (h : Toll l F n D g r) (j : Toll l F n D k s) :
    Toll l F n D (g*k) (r+s) := by
  obtain ⟨p,hp⟩ := gates.mp h.unit
  obtain ⟨q,hq⟩ := gates.mp j.unit
  refine Cost.of (hp.mul hq) ((dist_triangle _ (travel p (input l F n D)) _).trans ?_)
  rw [travel_mul,add_comm r,add_mul]
  exact add_le_add ((dist_run ..).trans_le (j.fee hq)) (h.fee hp)

lemma Toll.conj (h : Toll l F n D g r) {u} (j : Toll l F n D u 0)
    (eqn : k*u = u*g) :
    Toll l F n D k r := by
  obtain ⟨v,hv⟩ := gates.mp j.unit
  have eq : travel v (input l F n D) = input l F n D := by simpa using j.fee hv
  have c := j.mul h
  rw [zero_add,← eqn] at c
  obtain ⟨p,hp⟩ := gates.mp (show IsUnit k by
    obtain ⟨z,rfl⟩ := j.unit
    simpa [mul_assoc] using c.unit.mul z⁻¹.isUnit)
  refine Cost.of hp ?_
  simpa only [travel_mul,eq] using c.fee (hp.mul hv)

lemma Toll.prod (L : List l.Cloud) (h : ∀ g ∈ L, Toll l F n D g r) :
    Toll l F n D L.prod (L.length * r) := by
  induction L with
  | nil => simpa using Toll.one
  | cons g L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact a.mul (ih b)

lemma Toll.gap (h : Toll l F n D k r) (hg : IsUnit g) :
    Gap l F n D g (g*k) r := by
  refine ⟨⟨hg,hg.mul h.unit⟩, fun p q hp hq => ?_⟩
  obtain ⟨v,hv⟩ := gates.mp h.unit
  rw [hq.unique (hp.mul hv), travel_mul, dist_comm]
  exact (dist_run ..).trans_le (h.fee hv)

end

variable (l F n D)

lemma start : moved l F n D (mom l F n) 1 = input l F n D := by
  rw [moved,mom,quantumWire,quantumWire,F.zip_flask]
  rfl

lemma adjust (x : page(l.A)) :
    dist (moved l F n D (mom l F n)) (moved l F n D x) = dist (mom l F n) x := by
  simp [moved,dist_pack_left,dist_pack_right]

lemma bit (x : page(l.A)) :
    dist (moved l F n D x 1) (moved l F n D x) ≤ 4 * F.unit n := by
  simp only [moved,dist_run,dist_pack_left]
  apply markDistance _ _ (F.warm_page ..)
  rw [F.rate_page]
  exact mul_le_mul_of_nonneg_left
    ((Real.log_le_self (by positivity)).trans (by norm_num)) (by positivity)

section
variable {i j : Bool} (h : i ≠ j) (a : l.F → ℂ)

omit [InterpolationSystem] [Digit] in
private lemma el (h : i ≠ j) (c) (f) :
    elementary l i j a c f = (block fun p => additive h (c p * a f)).val := by
  ext
  rw [elementary,ctrl_apply,block_apply,additive_val]

include h

lemma hued (b : l.A → ℝ) : ReferenceChoice l F n D i j a (fun p => rot (b p)) := by
  let d p (r : Bool) : ℂˣ := if r = i then Units.mk0 (rot (b p)) (Complex.exp_ne_zero _) else 1
  let v := block (fun p => diag (d p))
  have u : Uni v := .block (fun p => .diag (fun r => by unfold d; split <;> simp [rot]))
  have e : v.val = hue l i (fun p => rot (b p)) := by
    ext ⟨p,r⟩ ⟨q,s⟩
    by_cases hr : r=i <;> simp [v,hue,d,hr,Matrix.diagonal_apply,ite_and]
    rfl
  refine ⟨fun _ => by simp [rot], e ▸ u, ?_,?_⟩
  · exact Cost.of (p := fun _ => v) (fun _ => e) (by rw [input,travel_reader _ _ _ _ _ u,dist_self,zero_mul])
  · funext f
    rw [Pi.mul_apply,Pi.mul_apply,el l a h,el l a h,← e,← Units.val_mul,← Units.val_mul]
    unfold v
    rw [← map_mul,← map_mul]
    apply congrArg
    apply congrArg
    funext p
    rw [Pi.mul_apply,Pi.mul_apply,← eq_mul_inv_iff_mul_eq,diag_additive]
    simp [d,h.symm]
    rfl

-- As GateCosts Bid.block_wave on Bit; here Bool, explicitly exposing phases.
lemma split [PreservesMeans] [F.MatchedTemperature] (hD : 0 ≤ D) {r} (hr : 1 ≤ r)
    (bill : Tab (shear l i j a) ((r*F.k)^2)) (c) (hc : ∀ p, ‖c p‖ ≤ 1) :
    Split l F n D i j a c r := by
  obtain ⟨b,d,s⟩ := splits one_pos hc
  have e : c = (fun p => rot (b p)) + fun p => rot (d p) := by funext; rw [s]; simp
  have f : elementary l i j a c =
      elementary l i j a (fun p => rot (b p)) * elementary l i j a (fun p => rot (d p)) := by
    funext
    rw [e, Pi.mul_apply,el l a h,el l a h,el l a h, ← Units.val_mul,← map_mul]
    simp only [Pi.add_apply, add_mul, additive_add]
    rfl
  have w := hued F n D l h a
  have m (x) : Cost l F n (moved l F n D x) (elementary l i j a 1) (2*r) := by
    refine Cost.of (p := fun f => (1 : ComplexGL l.A).kronecker (additive h (a f)))
      (fun _ => by rw [el l a h]; simp only [Pi.one_apply,one_mul,block_const]) ((paid_site ..).mp ?_)
    exact (reader_ok (neg_nonpos.mpr hD) le_rfl (p := fun f => additive h (a f))
      (zero_le_one.trans hr) bill).prepend x
  refine ⟨⟨_,_,w b,w d,e,f⟩,m,?_⟩
  have k : Toll l F n D (elementary l i j a 1) (2*r+2*4) := by
    rw [Toll,← start]
    exact (m _).push (bit ..)
  rw [f]
  exact ((k.conj (w b).fix (w b).adj).mul (k.conj (w d).fix (w d).adj)).raise (by linarith)

end

variable {F}

lemma exposedPerm {Y Y' : Safe F.b.arch} {y : Dome F.C F.Bin Y} {Z : F.ι → Type}
    {f : ∀ i, Y i → Z i} (h : Shows 0 y f) (e : ∀ i, Y i ≃ Y' i) :
    Shows 0 (run (AdmissibleGate.perm e) y) (fun i x => f i ((e i).symm x)) := by
  obtain ⟨A,B,v,a,b,p,_,rfl,d,h⟩ := h
  exact ⟨A,B,fun i => (v i).trans (e i),a,b,p,trivial,
    by rw [← run_seq,AdmissibleGate.PermTrace.perm_seq],d,h.perm _⟩

lemma signal_test (hD : 0 ≤ D) {x} (h : exposed l F n x) (d : l.F → Bool → ℂ) :
    Shows 0 (moved l F n D x) (stackKey F n fun z =>
      if z.2.1 = 0 then 0 else d z.1 z.2.2) := by
  have t : DigitWindows 0 (F.flask n l.F (-D) 0) := .bulb (F.warm_page ..) (neg_nonpos.mpr hD) le_rfl
  have b : DigitWindows 0 (quantumWire F n Bool 0) := .bulb (F.warm_page ..) le_rfl le_rfl
  rw [moved,← run_swap (quantumWire ..) x]
  convert (exposedPerm (t.prepend (exposedPerm
    (exposedPerm (b.prepend h)
      (Y' := F.page n l.A ◇ F.page n Bool) (fun _ => Equiv.prodComm ..))
    (Y' := F.page n l.Wire) (rowZip _ _ _)))
    (Y' := F.page n (l.F × l.Wire)) (rowZip _ _ _)).map
      (G := fun i => Site F n i → ℂ)
      (fun _ z j => if z.2.2 j then 0 else d (z.1 j) (z.2.1 j)) using 1
  funext i z j
  change _ = if signal l (z j).2.1 then _ else _
  exact if_congr (decide_eq_true_iff).symm rfl rfl

lemma test_cost [PreservesMeans] [F.MatchedTemperature] (hD : 0 ≤ D) {x} (h : exposed l F n x)
    {d r} (hr : 1 ≤ r) (hd : l.Test d F.k r) :
    Cost l F n (moved l F n D x) (l.test d) (2*r) := by
  let k f j := Complex.log (d f j)
  let w (z : l.F × l.Wire) := if z.2.1 = 0 then 0 else k z.1 z.2.2
  refine Cost.of (p := fun f => wave (fun y => w (f,y))) ?_ ?_
  · intro f
    rw [wave_val]
    apply congrArg Matrix.diagonal
    funext y
    by_cases t : y.1 = 0 <;> simp [w,t,k,Complex.exp_log (hd.ne _ _)]
  rw [travel,block_wave]
  change fare _ (wind F n fun _ => wave w) ≤ _
  apply le_trans (b := peak (wind F n fun _ => wave w))
  · let p := fun i z => ∑ j, stackKey F n w i z j
    have e : wind F n (fun _ => wave w) = bend p := by
      funext
      rw [wind_apply,spread_wave]
      rfl
    rw [e]
    exact (signal_test n D l hD h k).bill (d := p) (fun _ _ _ h => congrArg (∑ j, · j) h)
      (e ▸ (light_wind _ _ _ ⟨_,.of_forall fun _ => le_rfl⟩))
  rw [peak_wind _ _ ThermalInput.MatchedTemperature.charge, sd_pitch_wave]
  refine sq_budget (zero_le_one.trans hr) ((sd_sq_le _).trans ?_)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  rintro ⟨p,j⟩ -
  by_cases hp : p = 0
  · simpa [w,hp] using sq_nonneg (r*F.k)
  · simpa [w,hp,k,Complex.log_re] using hd.bound j

variable (F)

lemma prices [PreservesMeans] [F.MatchedTemperature] (hD : 0 ≤ D) : Prices l F n D where
  gates _ := gates
  acts _ _ v := by ext;rw [block_apply,ctrl_apply,v]
  start := start ..
  bit _ := bit ..
  pressDist _ := adjust ..
  light := showsMarker ..
  test hr t := by
    obtain ⟨x,h,e⟩ := showsMarker F n (signal l)
    have w : dist (input l F n D) (moved l F n D x) ≤ (4+4)* F.unit n := by
      rw [← start, add_mul]
      exact (dist_triangle _ _ _).trans (add_le_add (bit ..) ((adjust ..).trans_le e))
    exact ⟨fun _ h => test_cost _ _ _ hD h hr t,
      ((test_cost _ _ _ hD h hr t).push w).raise (by linarith)⟩
  shear h _ _ r w := split _ _ _ _ h _ hD r w
  coded := by
    intros
    refine ⟨shows_press .., (dist_press ..).trans_le ?_⟩
    rw [sub_zero, abs_one,mul_one,← Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩) (F.unit_pos _).le
    have e : shannon (signal l) ≤ 2 :=
      (shannon_le_target ..).trans ((Real.log_le_self (by positivity)).trans (by norm_num))
    linarith only [e]

lemma switch (w : Prices l F n D) : Switch l F n D := by
  intro τ a d L Φ G hd hL ζ C hc r t
  have hr := t.morph.1
  have p := (w.test hr (t.tests _ (.inl rfl)).1).2
  have q := (w.test hr (t.tests _ (.inr rfl)).1).2
  have s (v) (h : v ∈ L) : Toll l F n D (l.pin Φ ζ v) (32*r) := by
    obtain ⟨coef,e,_,bill,_⟩ := t.shear v h
    rw [e]
    exact (w.shear v.edge hr bill _ coef).done
  refine ⟨hr,p,s,q,?_⟩
  have u := Toll.prod (L.map (l.pin Φ ζ)) (List.forall_mem_map.mpr s)
  rw [t.actual,mul_assoc,mul_assoc]
  apply Toll.gap _ t.morph.2.1
  refine (p.mul (u.mul q)).raise ?_
  rw [List.length_map]
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  apply (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right hL.length (show 0 ≤ 32*r by positivity)) le_rfl)).trans
  unfold r Level.pressure
  exact le_of_eq (by ring)

variable [PreservesMeans] [F.MatchedTemperature] {r : ℝ}

lemma hot (hr : 0 ≤ r) {g : Mat l.Wire} (u : IsUnit g)
    (h : Bill g ((r * F.k)^2)) : Toll l F n D (fun _ => g) (2*r) := by
  refine Cost.of (p := fun _ => u.unit) (fun _ => rfl) ((paid_site ..).mp (Paid.const ?_))
  refine ((taps.quantum (F.warm_page ..) _).2 (wind F n fun _ => u.unit)
    (light_wind _ _ _ ⟨_, .of_forall fun _ => le_rfl⟩)).trans ?_
  rw [peak_wind _ _ ThermalInput.MatchedTemperature.charge]
  exact sq_budget hr (sd_sq_bill h)

lemma anarch (hD : 0 ≤ D) (hr : 0 ≤ r) {g : l.Cloud} (u : IsUnit g)
    (h : Tab g ((r * F.k)^2)) (high : √(Real.log l.M) ≤ r) :
    Toll l F n D g (6*r) := by
  have b := neg_nonpos.mpr hD
  obtain ⟨p,hp⟩ := gates.mp u
  have c : Cost l F n (reader F n _ _ (-D) 1 1) g (2*r) :=
    Cost.of hp ((paid_site ..).mp (reader_ok (b.trans zero_le_one) le_rfl hr (funext hp ▸ h)))
  rw [show 6*r = 2*r + 2*(2*r) by ring]
  apply c.push
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (F.unit_pos _).le)
  -- as CuspComparison.LocalCusp.bar_gap
  rw [input,reader,reader,dist_run,dist_pack_right,F.dist_flask_sq _ _ b (b.trans zero_le_one)]
  simp [width,Level.F,Plane]
  rw [mul_comm (2*r), mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith only [(Real.sqrt_le_iff.mp high).2,sq_nonneg r]

end Repair
end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
