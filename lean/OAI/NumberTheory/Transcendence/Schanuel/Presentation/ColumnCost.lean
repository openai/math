module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ArrowLaws
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume
import OAI.NumberTheory.Transcendence.Tensor.Price.Width
import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

private lemma perimeter_bound {a b u v l t h r : ℝ} (hs : l + u = v + t)
    (hl : -r ≤ l) (ht : t ≤ r) (ha : a ≤ h + r) (hb : b ≤ h + r) :
    (a + (u - v) + b) / 2 ≤ h + 2 * r := by linarith

/-- Polygonal sharing bound for wall sites plus a hub. -/
theorem hubWidth (s : Side) (h : ℝ) (ws : Finset ℝ) (hw : ws.Nonempty)
    {r : ℝ} (hr : ∀ y ∈ ws, |y| ≤ r) :
    Width (insert (s.hub h) (wall '' (ws : Set ℝ))) (|h| + 2 * r) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hw.card_pos.ne'
  let e := ws.orderIsoOfFin hn
  let y := fun i => (e i).val
  let f : Fin (n+1+1) → Tensor.Plane := Fin.cons (s.hub h) (fun i => wall (y i))
  apply ((width_polygon f).subset ?_).mono
  swap
  · rintro _ (rfl|⟨z,hz,rfl⟩)
    · exact ⟨0,rfl⟩
    · obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
      exact ⟨i.succ, by simp [f,y,hi]⟩
  have d (i : Fin n) :
      dist (f i.succ.castSucc) (f i.succ.succ) = y i.succ - y i.castSucc := by
    simp [f, dist_wall]
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (e.monotone Fin.castSucc_lt_succ.le))
  rw [semiPerim, Fin.sum_univ_succ]
  simp only [d, Finset.sum_sub_distrib]
  rw [dist_comm _ (f 0)]
  have hy (i) : |y i| ≤ r := hr _ (e i).property
  have dr (i : Fin (n+1)) : dist (f 0) (f i.succ) ≤ |h| + r := by
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    exact (s.dist_hub_wall_le h (y i)).trans (add_le_add le_rfl (hy i))
  exact perimeter_bound ((Fin.sum_univ_succ y).symm.trans (Fin.sum_univ_castSucc y))
    (abs_le.mp (hy 0)).1 (abs_le.mp (hy (Fin.last n))).2 (dr 0) (dr (Fin.last n))

theorem wallWidth (ws : Finset ℝ) (hw : ws.Nonempty)
    {r : ℝ} (hr : ∀ y ∈ ws, |y| ≤ r) :
    Width (wall '' (ws : Set ℝ)) (2 * r) := by
  simpa using (hubWidth .east 0 ws hw hr).subset (Set.subset_insert ..)

theorem PortLayout.sceneWidth (m : PortLayout) (s : Side) (h : ℝ) (X : Type) :
    Width (m.scene (s.hub h) X).supp (|h| + 2 * m.rad) :=
  (hubWidth _ _ m.sites m.sites_nonempty (fun _ => m.le_rad)).subset
    (by simpa using m.scene_supp (s.hub h) X)

theorem PortLayout.bankWidth (m : PortLayout) : Width m.bank.supp (2 * m.rad) :=
  (wallWidth _ m.sites_nonempty (fun _ => m.le_rad)).subset (by simpa using m.bank_supp)

theorem PortLayout.pairWidth (m n : PortLayout) :
    Width (m.bank.prod n.bank).supp (2 * max m.rad n.rad) := by
  rw [← PortLayout.prod_bank]
  exact (m.prod n).bankWidth.mono (mul_le_mul_of_nonneg_left (m.rad_prod_le n) (by norm_num))

namespace Cost

variable {t a b : ℝ} {m n k : PortLayout} {E : Matrix n.port m.port ℂ}

lemma mono (h : Cost t m n E a) (ht : 0 < t) (he : a ≤ b) : Cost t m n E b :=
  ⟨h.nonneg.trans he,h.tp.mono he,h.op.mono (by gcongr)⟩

lemma norm_le [DecidableEq m.port] (h : Cost t m n E a) : ‖E‖ ≤ Real.exp (a / t) :=
  (ThermalPrice.op_iff ..).mp h.op

lemma tpBank (h : Cost t m n E a) : TP (n.bank.prod m.bank) (ThermalPrice.vec E) a := h.tp

lemma zero (t : ℝ) (m n : PortLayout) : Cost t m n 0 0 where
  nonneg := le_rfl
  tp := TP.zero _ _
  op := by simp [ThermalPrice.op_iff]

lemma of_pure (t : ℝ) (ho : ThermalPrice.Op E 1) (hp : (n.bank.prod m.bank).Pure (ThermalPrice.vec E)) :
    Cost t m n E 0 :=
  ⟨le_rfl,hp.tp,by simpa using ho⟩

lemma one (t : ℝ) (m : PortLayout) [DecidableEq m.port] : Cost t m m 1 0 := by
  apply of_pure _ ThermalPrice.Op.one
  unfold ThermalPrice.vec
  simp only [one_apply]
  exact Layout.pure_eq (m.bank.local_fst m.bank) (m.bank.local_snd m.bank)

lemma atom (t y : ℝ) {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] {E : Matrix Y X ℂ} (he : ‖E‖ ≤ 1) :
    Cost t (.atom y X) (.atom y Y) E 0 := by
  apply of_pure _ ((ThermalPrice.op_iff E _).mpr he)
  rw [PortLayout.atom_bank, PortLayout.atom_bank]
  apply Layout.At.pure (s := wall y)
  exact fun _ _ h => congrArg _ (Prod.ext (h.1 rfl) (h.2 rfl))

lemma smul (h : Cost t m n E a) {c : ℂ} (hc : ‖c‖ ≤ 1) : Cost t m n (c • E) a where
  nonneg := h.nonneg
  tp := h.tp.smul c
  op := by
    rw [ThermalPrice.op_iff, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h.norm_le

lemma neg (h : Cost t m n E a) : Cost t m n (-E) a := by
  simpa using h.smul (c := -1) (by simp)

lemma transpose (h : Cost t m n E a) : Cost t n m Eᵀ a where
  nonneg := h.nonneg
  tp := h.tp.pull (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)
  op := h.op.transpose

lemma mul {F : Matrix m.port k.port ℂ} (h : Cost t m n E a) (g : Cost t k m F b) :
    Cost t k n (E * F) (a + b) where
  nonneg := add_nonneg h.nonneg g.nonneg
  tp := by
    let L := (n.bank.prod k.bank).prod m.bank
    have he : L.Local (n.bank.prod m.bank) (fun p => (p.1.1,p.2)) :=
      fun _ _ _ h => ⟨h.1.1,h.2⟩
    have hf : L.Local (m.bank.prod k.bank) (fun p => (p.2,p.1.2)) :=
      fun _ _ _ h => ⟨h.2,h.1.2⟩
    exact ((h.tpBank.pull he).mul (g.tpBank.pull hf)).contract
  op := by
    rw [add_div, Real.exp_add]
    exact h.op.mul g.op

private lemma overhead (I : Type) [Fintype I] {r : ℝ} (ht : 0 < t) (hr : t ≤ r) :
    (∑ _ : I, Real.exp (a / t)) ≤ Real.exp ((a + r * bits I) / t) := by
  rw [add_div, Real.exp_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (card_le_rpow_bits I).trans
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (bits_nonneg _)
  apply (Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)).trans
  norm_num; exact (one_le_div ht).mpr hr

lemma sum' {I : Type} [Fintype I] [Nonempty I] {F : I → Matrix n.port m.port ℂ} {r : ℝ}
    (ht : 0 < t) (htr : t ≤ r) (hr : 2 * max n.rad m.rad ≤ r)
    (h : ∀ i, Cost t m n (F i) a) : Cost t m n (∑ i, F i) (a + r * bits I) where
  nonneg := add_nonneg (h Classical.ofNonempty).nonneg
    (mul_nonneg (ht.le.trans htr) (bits_nonneg _))
  tp := (TP.sum ((n.pairWidth m).mono hr) (fun i => (h i).tpBank)).congr
    (fun _ => (Matrix.sum_apply ..).symm)
  op := (ThermalPrice.Op.sum _ (fun i _ => (h i).op)).mono (overhead _ ht htr)

lemma sum {I : Type} [Fintype I] [Nonempty I] {F : I → Matrix n.port m.port ℂ}
    (ht : 0 < t) (h : ∀ i, Cost t m n (F i) a) :
    Cost t m n (∑ i, F i) (a + (2 * max m.rad n.rad + t) * bits I) := by
  have hr : 0 ≤ max m.rad n.rad := le_max_of_le_left m.rad_nonneg
  exact sum' ht (le_add_of_nonneg_left (by positivity))
    (by rw [max_comm]; exact le_add_of_nonneg_right ht.le) h

lemma add {F : Matrix n.port m.port ℂ}
    (h : Cost t m n E a) (g : Cost t m n F b) (ht : 0 < t) :
    Cost t m n (E + F) (max a b + (2 * max m.rad n.rad + t)) := by
  have k : ∀ i : Bool, Cost t m n (bif i then E else F) (max a b)
    | false => g.mono ht (le_max_right ..)
    | true => h.mono ht (le_max_left ..)
  simpa using sum ht k

end Cost

section
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma PP.sol_wire (y : ℝ) (v x : X → ℂ) :
    (wire y X).Sol v x ↔ v = x := by
  rw [sol_pp, Gen.wire_mat, one_mulVec]

lemma PP.wire_action (y : ℝ) (M : Matrix Y X ℂ) : (wire y X).Action (wire y Y) M M :=
  fun _ _ h => (sol_wire ..).mpr (congrArg M.mulVec ((sol_wire ..).mp h))

end

section

variable {X Y Z : Type}

/-- Selection matrix. -/
def probe (f : X → Y) : Matrix X Y ℂ :=
  (1 : Matrix Y Y ℂ).submatrix f id

lemma probe_apply [DecidableEq Y] (f : X → Y) (x y) :
    probe f x y = if f x = y then 1 else 0 := by
  by_cases h : f x = y <;> simp [probe, one_apply, h]

variable [Fintype Y]

@[simp] lemma probe_mulVec (f : X → Y) (v : Y → ℂ) :
    probe f *ᵥ v = v ∘ f :=
  funext fun x => congrFun (one_mulVec v) (f x)

lemma probe_mul (f : X → Y) (M : Matrix Y Z ℂ) :
    probe f * M = M.submatrix f id := by
  ext x z
  exact congrArg (fun N => N (f x) z) (Matrix.one_mul M)

lemma mul_probe (f : X → Y) (M : Matrix Z Y ℂ) :
    M * (probe f)ᵀ = M.submatrix id f :=
  transpose_injective (by rw [transpose_mul, transpose_transpose, probe_mul]; rfl)

omit [Fintype Y] in
lemma probe_transpose_mulVec [Fintype X] {f : X → Y} (hf : Function.Injective f) (v : X → ℂ) :
    (probe f)ᵀ *ᵥ v = Function.extend f v 0 := by
  ext y
  simp only [mulVec, dotProduct, transpose_apply, probe_apply]
  by_cases h : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := h
    simp [hf.eq_iff, hf.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    exact Finset.sum_eq_zero fun x _ => by rw [ite_eq_right (fun hx => h ⟨x,hx⟩), zero_mul]

end

lemma probe_op {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y}
    (hf : Function.Injective f) : ThermalPrice.Op (probe f) 1 :=
  ⟨zero_le_one, fun _ => by rw [probe_mulVec, one_mul]; exact ThermalPrice.eu_comp_le _ hf⟩

lemma probe_pure {S X Y : Type} [Finite Y] {L : Layout S X} {M : Layout S Y}
    {f : X → Y} (hf : L.Local M f) :
    (L.prod M).Pure (ThermalPrice.vec (probe f)) := by
  unfold ThermalPrice.vec
  simp only [probe_apply]
  exact Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M)

lemma Cost.probe (t : ℝ) {m n : PortLayout} {f : m.port → n.port}
    (hf : Function.Injective f) (hl : m.net.Local n.net f) :
    Cost t n m (probe f) 0 :=
  .of_pure t (probe_op hf) (probe_pure (hl.map wall))

namespace PortLayout

variable {I : Type} [Fintype I] [Nonempty I] (m : I → PortLayout)

/-- Projection to a sector. -/
def tagOut (i : I) : Matrix (m i).port (sigma m).port ℂ := probe (tag m i)

/-- Injection into a sector. -/
def tagIn (i : I) : Matrix (sigma m).port (m i).port ℂ := (tagOut m i)ᵀ

@[simp] lemma tagOut_mulVec (i : I) (v : (sigma m).port → ℂ) :
    tagOut m i *ᵥ v = v ∘ tag m i := probe_mulVec ..

lemma tagIn_mulVec (i : I) (v : (m i).port → ℂ) :
    tagIn m i *ᵥ v = Function.extend (tag m i) v 0 :=
  probe_transpose_mulVec (tag_injective ..) _

@[simp] lemma tagOut_tagIn (i : I) [DecidableEq (m i).port] :
    tagOut m i * tagIn m i = 1 := by
  rw [tagIn, tagOut, probe_mul]
  ext x y
  simp [probe_apply, one_apply, (tag_injective m i).eq_iff, eq_comm]

lemma tagOut_tagIn_zero {i j : I} (h : i ≠ j) :
    tagOut m i * tagIn m j = 0 := by
  rw [tagIn, tagOut, tagOut, probe_mul]
  ext x y
  rw [submatrix_apply, transpose_apply, probe_apply, ite_eq_right]
  · rfl
  · exact fun he => h (congrArg Sigma.fst
      (tag_sigma_injective m (a₁ := ⟨i,x⟩) (a₂ := ⟨j,y⟩) he.symm))

lemma tag_local (i : I) : (m i).net.Local (sigma m).net (tag m i) :=
  fun _ _ _ => (tag_rel ..).mpr

end PortLayout

variable {I : Type} [Fintype I] [Nonempty I]

lemma Cost.tagOut (t : ℝ) (m : I → PortLayout) (i : I) :
    Cost t (PortLayout.sigma m) (m i) (PortLayout.tagOut m i) 0 :=
  .probe t (PortLayout.tag_injective ..) (PortLayout.tag_local m i)

lemma Cost.tagIn (t : ℝ) (m : I → PortLayout) (i : I) :
    Cost t (m i) (PortLayout.sigma m) (PortLayout.tagIn m i) 0 :=
  (tagOut ..).transpose

namespace PP

variable {X Y Z : Type} {p : PP X} {q : PP Y}

lemma sol_zero (p : PP X) : p.Sol 0 0 := by
  rw [Sol, mulVec_zero]
  ext (_|_) <;> rfl

lemma Sol.add {v w x y} (h : p.Sol v x) (g : p.Sol w y) :
    p.Sol (v + w) (x + y) := by
  rw [Sol, mulVec_add, h, g]
  ext (_|_) <;> simp [pad]

lemma Sol.smul {v x} (h : p.Sol v x) (c : ℂ) :
    p.Sol (c • v) (c • x) := by
  rw [Sol, mulVec_smul, h]
  ext (_|_) <;> simp [pad]

section
variable [Fintype X]

lemma action_zero (p : PP X) (q : PP Y) : p.Action q 0 0 :=
  fun _ _ _ => by rw [zero_mulVec,zero_mulVec]; exact q.sol_zero

lemma action_one (p : PP X) [DecidableEq X] [DecidableEq p.portLayout.port] : p.Action p 1 1 :=
  fun _ _ h => by rwa [one_mulVec,one_mulVec]

lemma Action.smul {M E} (h : p.Action q M E) (c : ℂ) :
    p.Action q (c • M) (c • E) :=
  fun _ _ k => by rw [smul_mulVec,smul_mulVec]; exact (h k).smul _

lemma Action.add {M E N F} (h : p.Action q M E) (g : p.Action q N F) :
    p.Action q (M + N) (E + F) :=
  fun _ _ k => by rw [add_mulVec,add_mulVec]; exact (h k).add (g k)

lemma Action.mul [Fintype Y] {r : PP Z} {M E N F}
    (h : q.Action r N F) (g : p.Action q M E) :
    p.Action r (N * M) (F * E) :=
  fun _ _ k => by rw [← mulVec_mulVec,← mulVec_mulVec]; exact h (g k)

lemma action_sum {J : Type} (s : Finset J) {M : J → Matrix Y X ℂ}
    {E : J → Matrix q.portLayout.port p.portLayout.port ℂ}
    (h : ∀ j ∈ s, p.Action q (M j) (E j)) :
    p.Action q (∑ j ∈ s, M j) (∑ j ∈ s, E j) := by
  induction s using Finset.induction_on with
  | empty => simpa using action_zero p q
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

end

section
variable {A : I → Type} [∀ i, Fintype (A i)] (ps : ∀ i, PP (A i)) (i : I)

lemma sigma_out :
    (sigma ps).Action (ps i) (probe (Sigma.mk i)) (PortLayout.tagOut (fun i => (ps i).portLayout) i) :=
  fun _ _ h => by
    rw [probe_mulVec, PortLayout.tagOut_mulVec]
    exact (sol_sigma ..).mp h i

lemma sigma_in :
    (ps i).Action (sigma ps) (probe (Sigma.mk i))ᵀ (PortLayout.tagIn (fun i => (ps i).portLayout) i) :=
  fun v x h => (sol_sigma ..).mpr fun j => by
    rw [← PortLayout.tagOut_mulVec, mulVec_mulVec, probe_transpose_mulVec sigma_mk_injective]
    by_cases e : j = i
    · subst j
      simpa [sigma_mk_injective.extend_apply]
    · have z : (fun a => Function.extend (Sigma.mk i) x (0 : Sigma A → ℂ) ⟨j,a⟩) = 0 :=
        funext fun _ => Function.extend_apply' _ _ _ (by
          rintro ⟨_,he⟩
          exact e (congrArg Sigma.fst he.symm))
      rw [z, PortLayout.tagOut_tagIn_zero _ e, zero_mulVec]
      exact sol_zero _

end

/-- Modems for binary sum, false-left true-right. -/
abbrev pairLayout (p : PP X) (q : PP Y) (b : Bool) := (sides p q b).portLayout

lemma sol_sum' (p : PP X) (q : PP Y) (v : (p.sum q).portLayout.port → ℂ) (x : X ⊕ Y → ℂ) :
    (p.sum q).Sol v x ↔
      p.Sol (PortLayout.tagOut (pairLayout p q) false *ᵥ v) (x ∘ Sum.inl) ∧
      q.Sol (PortLayout.tagOut (pairLayout p q) true *ᵥ v) (x ∘ Sum.inr) := by
  rw [PortLayout.tagOut_mulVec, PortLayout.tagOut_mulVec]
  exact sol_sum ..

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (p : PP X) (q : PP Y)

omit [DecidableEq Y] in
lemma sum_fst :
    (p.sum q).Action p (fromCols 1 0) (PortLayout.tagOut (pairLayout p q) false) :=
  fun _ _ h => by
    rw [fromCols_mulVec, one_mulVec, zero_mulVec, add_zero]
    exact ((sol_sum' ..).mp h).1

omit [DecidableEq X] in
lemma sum_snd :
    (p.sum q).Action q (fromCols 0 1) (PortLayout.tagOut (pairLayout p q) true) :=
  fun _ _ h => by
    rw [fromCols_mulVec, one_mulVec, zero_mulVec, zero_add]
    exact ((sol_sum' ..).mp h).2

omit [Fintype Y] [DecidableEq Y] in
lemma sum_inl :
    p.Action (p.sum q) (fromRows 1 0) (PortLayout.tagIn (pairLayout p q) false) :=
  fun _ _ h => by
    rw [sol_sum', fromRows_mulVec, one_mulVec, zero_mulVec,
      mulVec_mulVec, mulVec_mulVec, PortLayout.tagOut_tagIn, PortLayout.tagOut_tagIn_zero _ (by decide),
      one_mulVec, zero_mulVec]
    exact ⟨h,q.sol_zero⟩

omit [Fintype X] [DecidableEq X] in
lemma sum_inr :
    q.Action (p.sum q) (fromRows 0 1) (PortLayout.tagIn (pairLayout p q) true) :=
  fun _ _ h => by
    rw [sol_sum', fromRows_mulVec, one_mulVec, zero_mulVec,
      mulVec_mulVec, mulVec_mulVec, PortLayout.tagOut_tagIn, PortLayout.tagOut_tagIn_zero _ (by decide),
      one_mulVec, zero_mulVec]
    exact ⟨p.sol_zero,h⟩

end PP

open Filter
variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z : Frame ι}

lemma Env.mild_t (W : Env ι) : W.Mild (fun i => W.t i / W.eps i) :=
  (W.mild_const 1).of_le fun i => (div_le_one (W.eps_pos i)).mpr (W.t_le i)

namespace Rep

variable {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
  {M M' : Mats Y X} {N : Mats Z Y} {T : Mats Z X}

private lemma lit_comp_proof (h : q.Lit r N) (g : p.Lit q M) :
    p.Lit r (fun i => N i * M i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨fun i => a i + b i, by simpa [add_div] using ha.add hb, ?_⟩
  filter_upwards [h,g]
  rintro i ⟨E,hE,h⟩ ⟨F,hF,g⟩
  exact ⟨_,hE.mul hF,h.mul g⟩

private lemma lit_add_proof (h : p.Lit q M) (g : p.Lit q M') :
    p.Lit q (fun i => M i + M' i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨fun i => max (a i) (b i) +
    (2 * max (p.pp i).portLayout.rad (q.pp i).portLayout.rad + W.t i), ?_, ?_⟩
  · simp only [add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact (ha.max hb).add (((p.rad.max q.rad).const_mul (by norm_num)).add W.mild_t)
  · filter_upwards [h,g]
    rintro i ⟨E,hE,h⟩ ⟨F,hF,g⟩
    exact ⟨_,hE.add hF (W.t_pos i),h.add g⟩

lemma lit_sum_fst (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).Lit p (fun _ => fromCols 1 0) :=
  lit_of_cost_zero fun i => ⟨_,
    Cost.tagOut _ ((p.pp i).pairLayout (q.pp i)) false, PP.sum_fst ..⟩

lemma lit_sum_snd (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).Lit q (fun _ => fromCols 0 1) :=
  lit_of_cost_zero fun i => ⟨_,
    Cost.tagOut _ ((p.pp i).pairLayout (q.pp i)) true, PP.sum_snd ..⟩

lemma lit_sum_inl (p : Rep W d X) (q : Rep W d Y) :
    p.Lit (p.sum q) (fun _ => fromRows 1 0) :=
  lit_of_cost_zero fun i => ⟨_,
    Cost.tagIn _ ((p.pp i).pairLayout (q.pp i)) false, PP.sum_inl ..⟩

lemma lit_sum_inr (p : Rep W d X) (q : Rep W d Y) :
    q.Lit (p.sum q) (fun _ => fromRows 0 1) :=
  lit_of_cost_zero fun i => ⟨_,
    Cost.tagIn _ ((p.pp i).pairLayout (q.pp i)) true, PP.sum_inr ..⟩

private lemma lit_rows_proof :
    p.Lit (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Lit q M ∧ p.Lit r T := by
  constructor
  · intro h
    exact ⟨by simpa [fromCols_mul_fromRows] using lit_comp_proof (lit_sum_fst q r) h,
           by simpa [fromCols_mul_fromRows] using lit_comp_proof (lit_sum_snd q r) h⟩
  · rintro ⟨h,g⟩
    refine (lit_add_proof (lit_comp_proof (lit_sum_inl q r) h)
      (lit_comp_proof (lit_sum_inr q r) g)).congr (.of_forall fun i => ?_)
    ext (_|_) <;> simp [fromRows_mul]

private lemma lit_cols_proof :
    (p.sum q).Lit r (fun i => fromCols (T i) (N i)) ↔ p.Lit r T ∧ q.Lit r N := by
  constructor
  · intro h
    exact ⟨by simpa [fromCols_mul_fromRows] using lit_comp_proof h (lit_sum_inl p q),
           by simpa [fromCols_mul_fromRows] using lit_comp_proof h (lit_sum_inr p q)⟩
  · rintro ⟨h,g⟩
    refine (lit_add_proof (lit_comp_proof h (lit_sum_fst p q))
      (lit_comp_proof g (lit_sum_snd p q))).congr (.of_forall fun i => ?_)
    ext x (_|_) <;> simp [mul_fromCols]

end Rep

theorem Kit.of_estimates : Kit where
  identity _ _ := Cost.one ..
  laws := {
    zero _ _ := Rep.lit_of_cost_zero fun _ => ⟨_,Cost.zero ..,PP.action_zero ..⟩
    scalar _ _ hc := Rep.lit_of_cost_zero fun i =>
      ⟨_,(Cost.one ..).smul (hc i),(PP.action_one _).smul _⟩
    comp := Rep.lit_comp_proof
    rows := Rep.lit_rows_proof
    cols := Rep.lit_cols_proof }

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
