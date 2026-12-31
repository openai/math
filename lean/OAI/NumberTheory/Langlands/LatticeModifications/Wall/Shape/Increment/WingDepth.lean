module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shear
import OAI.NumberTheory.Langlands.TeichMul
import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Leading order of the wing projection: the chart preserves maximum
centered radius. The Frobenius input is of higher order;
previous edge increments then detected recursively. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment

open Langlands

open Langlands.AG

section

variable {p : ℕ} [Fact p.Prime]
  {A : Type} [CommRing A] [PerfectRing A p]

private lemma dvd_teich (a : A) (x : WittVector p A) :
    WittVector.teichmuller p a ∣ x ↔ ∀ i, a ∣ x.digit i := by
  constructor
  · rintro ⟨y,rfl⟩ i; rw [WittVector.digit_teichmuller_mul]; exact dvd_mul_right ..
  · intro h; choose z hz using h
    obtain ⟨y,hy⟩ := WittVector.exists_digit (p := p) z
    refine ⟨y, WittVector.ext_digit fun i => ?_⟩
    rw [WittVector.digit_teichmuller_mul,hy,hz]

private def modD (p : ℕ) [Fact p.Prime] (a : A) :=
  Ideal.Quotient.mk (Ideal.span {WittVector.teichmuller p a})

private lemma modD_zero (a : A) (x : WittVector p A) :
    modD p a x = 0 ↔ ∀ i, a ∣ x.digit i := by
  rw [modD,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,dvd_teich]


private lemma reg_modD [ZeroCast A p] (a : A) : IsRegular (modD p a p) := by
  have h : IsRightRegular (modD p a p) := by
    intro x y h
    rw [← sub_eq_zero]
    replace h : (x-y) * modD p a p = 0 := by rw [sub_mul]; exact sub_eq_zero.mpr h
    obtain ⟨w,hw⟩ := (Ideal.Quotient.mk_surjective (x-y))
    change modD p a w = _ at hw
    rw [← hw,← map_mul,modD_zero, ← pow_one (p : WittVector p A)] at h
    rw [← hw,modD_zero]
    intro i; simpa only [WittVector.digit_mul_pow_add] using h (i+1)
  refine ⟨?_,h⟩
  intro x y e; apply h; dsimp; rwa [mul_comm,mul_comm y]

private lemma src_dst [ZeroCast A p] {n : ℕ} {E : Type} {s : Step n E}
    (u : s.Edge (p : WittVector p A)) {a : A}
    (hu : Gauge.map (modD p a) (Step.Edge.src u) = 1) :
    Gauge.map (modD p a) (Step.Edge.dst u) = 1 := by
  have he : Step.Edge.map (modD p a) rfl u = 1 :=
    Step.Edge.src_injective (reg_modD _) hu
  exact congrArg Step.Edge.dst he


private lemma jet_dvd (a : A) (x : WittVector p A) (l : ℕ) :
    JetRing.of (l := l) (WittVector.teichmuller p a) ∣ JetRing.of x ↔
      ∀ i < l, a ∣ x.digit i := by
  constructor
  · rintro ⟨z,hz⟩ i hi
    obtain ⟨w,rfl⟩ := JetRing.of_surjective z
    rw [← map_mul, JetRing.of_eq_iff] at hz
    have he := hz i (by simpa)
    rw [← WittVector.digit_pow, ← WittVector.digit_pow,
      WittVector.digit_teichmuller_mul] at he
    rw [show x.digit i = a * _ from (powMulEquiv A _).injective he]
    exact dvd_mul_right ..
  · intro h; choose! z hz using h
    obtain ⟨w,hw⟩ := WittVector.exists_digit (p := p) z
    refine ⟨JetRing.of w,?_⟩
    rw [← map_mul, JetRing.of_eq_iff]
    intro i hi
    rw [← WittVector.digit_pow, ← WittVector.digit_pow,
      WittVector.digit_teichmuller_mul,hw,hz i (by simpa using hi)]

private lemma dvd_equiv {x y : WittVector p A} {a : A} (l : ℕ)
    (h : modD p a x = modD p a y) :
    (∀ i < l, a ∣ x.digit i) ↔ (∀ i < l, a ∣ y.digit i) := by
  rw [← sub_eq_zero, ← map_sub,modD_zero, ← dvd_teich] at h
  replace h := map_dvd (JetRing.of (l := l)) h
  rw [map_sub] at h
  rw [← jet_dvd, ← jet_dvd]
  exact ⟨fun hx => by simpa using dvd_sub hx h,
    fun hy => by simpa using dvd_add h hy⟩


end

open Profile Gauge

variable {R : Roster} {S : Shape R} {A : Type} [CommRing A]
    [PerfectRing A R.p] {l : ℕ}

private def thin (a : A) (v : S.Full l → A) (b : S.Block) : Prop :=
    ∀ (i : b.Idx) j, ¬ (Entry.Divided ⟨b,i⟩ ∧ j.val = 0) → a ∣ v (⟨b,i⟩,j)

def bits (l : ℕ) (y : S.Matrices (WittVector R.p A)) : S.Full l → A
  | (⟨b,e,i,j⟩,d) => ((matrix (y.block b) - 1) e i j).digit d

omit [PerfectRing A R.p] in
private lemma thin_all (a : A) (v : S.Full l → A) :
    (∀ b, thin a v b) ↔ ∀ d : S.Wing l, a ∣ v d.1 := by
  exact ⟨by rintro h ⟨⟨⟨b,i⟩,j⟩,hd⟩; exact h b i j hd,
    fun h b i j hd => h ⟨_,hd⟩⟩

omit [PerfectRing A R.p] in
private lemma thin_pad (a : A) (v : S.Wing l → A) (b) :
    thin a (pad v) b ↔ ∀ i : b.Idx, ∀ j, a ∣ pad v (⟨b,i⟩,j) := by
  refine ⟨fun h i j => ?_,fun h i j _ => h i j⟩
  rw [pad]
  split
  · exact dvd_zero _
  rename_i he
  simpa [pad,he] using h i j he


private lemma map_delta_mat {D : Type} [CommRing D] (f : WittVector R.p A →+* D)
    {v : S.Full l → A} (h : Good v) (b : S.Block) :
    matrix (Gauge.map f ((roll h).block b)) - 1 =
      MatFamily.map f (delta v b) := by
  change MatFamily.map _ (matrix ((roll h).block b)) - 1 = _
  rw [matrix_block_roll,map_add,map_one,add_sub_cancel_left]

private lemma through {v : S.Wing l → A} (h : Good (pad v))
    (y : S.Matrices (WittVector R.p A)) {a : A} {b : S.Block}
    (he : Gauge.map (modD R.p a) ((roll h).block b) =
      Gauge.map (modD R.p a) (y.block b)) :
    thin a (pad v) b ↔ thin a (bits l y) b := by
  have hmat : MatFamily.map (modD R.p a) (delta (pad v) b) =
      MatFamily.map (modD R.p a) (matrix (y.block b) - 1) := by
    rw [← map_delta_mat _ h, he,map_sub,map_one]
    rfl
  unfold thin
  apply forall_congr'
  rintro ⟨e,i,j⟩
  let r : S.Entry := ⟨b,e,i,j⟩
  let z := (matrix (y.block b) - 1) e i j
  have hh : modD R.p a (raw (pad v) r) = modD R.p a z := congrArg (fun x => x e i j) hmat
  change (∀ d, ¬ (r.Divided ∧ d.val = 0) → a ∣ pad v (r,d)) ↔
    ∀ d : Fin l, ¬ (r.Divided ∧ d.val = 0) → a ∣ z.digit d

  constructor
  · intro h' d _
    refine (dvd_equiv l hh).mp ?_ _ d.isLt
    intro n hn
    rw [digit_raw,dite_eq_left hn]
    by_cases he : r.Divided ∧ n = 0
    · rw [pad,dite_eq_left he]; exact dvd_zero _
    exact h' _ he
  intro h' d _
  have hz : ∀ n < l, a ∣ z.digit n := by
    intro n hn
    by_cases he : r.Divided ∧ n = 0
    · rcases he with ⟨hr,rfl⟩
      refine (dvd_equiv 1 hh).mp ?_ _ Nat.zero_lt_one
      rintro _ hx
      obtain rfl := Nat.lt_one_iff.mp hx
      rw [digit_raw, dite_eq_left hn,pad,dite_eq_left ⟨hr,rfl⟩]
      exact dvd_zero _
    exact h' ⟨n,hn⟩ he
  simpa [digit_raw] using (dvd_equiv l hh).mpr hz d.val d.isLt

private lemma roll_tiny {v : S.Wing l → A} (h : Good (pad v))
    {a : A} {b} (hb : thin a (pad v) b) :
    Gauge.map (modD R.p a) ((roll h).block b) = 1 := by
  apply Gauge.matrix_injective
  rw [map_one,← sub_eq_zero, map_delta_mat]
  ext e i j
  rw [thin_pad] at hb
  change modD _ _ (raw (pad v) _) = 0
  rw [modD_zero]; intro n
  rw [digit_raw]; split
  · exact hb _ _
  exact dvd_zero _

omit [PerfectRing A R.p] in
private lemma shave_tiny (k : ℕ) {v : S.Wing l → A} {a b} (hb : thin a (pad v) b) :
    thin a (pad (shave k v)) b := by
  intro i j hd
  have h := hb i j hd
  cases b <;> simp [pad,shave,hd] at h ⊢

  · exact h
  · split
    · exact h
    · exact dvd_zero _

variable [NeZero l] [ZeroCast A R.p]
    (k : ℕ) [NeZero k]
    (F : Gauge R.n R.E (WittVector R.p A) →* Gauge R.n R.E (WittVector R.p A))
    (x : S.Matrices (WittVector R.p A))
    {v : S.Wing l → A} (h : Good (pad v))

private def inlets : S.Matrices (WittVector R.p A) :=
  fun i => Actors.incoming F (crew (h.shave k) i)

private lemma step {a : A} {b : S.Block}
    (hb : Gauge.map (modD R.p a) ((inlets k F h).block b) = 1) :
    thin a (pad v) b ↔ thin a (bits l (x⁻¹ * fly k F x h)) b := by
  refine through h _ ?_
  change Gauge.map _ (Matrices.equiv _ b) =
    Gauge.map _ (Matrices.equiv (x⁻¹ * ((inlets k F h)⁻¹ * x * _)) b)
  simp only [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply]
  change Gauge.map (modD R.p a) (Matrices.equiv (inlets k F h) b) = 1 at hb
  rw [hb,inv_one,one_mul,inv_mul_cancel_left]

private lemma edge_tiny {a : A} (i j)
    (hb : thin a (pad v) (Sum.inl ⟨i,j⟩)) :
    Gauge.map (modD R.p a) (Step.Edge.dst ((crew (h.shave k) i).edge j)) = 1 := by
  refine src_dst _ ?_
  change Gauge.map _ ((Actors.outgoing (crew (h.shave k) i)).before j) = _
  rw [outgoing_crew]
  exact roll_tiny _ (shave_tiny k hb)


private lemma march {a : A}
    (hf : ∀ i, Gauge.map (modD R.p a) (F (crew (h.shave k) i).close) = 1)
    {L T : S.Block → Prop}
    (hl : ∀ b, L b → thin a (pad v) b)
    (hs : ∀ b, Gauge.map (modD R.p a) ((inlets k F h).block b) = 1 →
      (L b ↔ T b)) :
    (∀ b, L b) ↔ ∀ b, T b := by
  suffices himp : (∀ b, L b) ∨ (∀ b, T b) → ∀ b, L b ↔ T b from
    ⟨fun u b => (himp (.inl u) b).mp (u b),
      fun u b => (himp (.inr u) b).mpr (u b)⟩
  intro he b
  have iv (i) (j : (S.profile i).Vertex) :
      Gauge.map (modD R.p a) (Actors.left F j (crew (h.shave k) i)) = 1 := by
    induction j using Fin.induction with
    | zero => exact hf i
    | succ j ih =>
      rw [Actors.left_succ]
      refine edge_tiny k h i (.inl j) (hl _ ?_)
      rcases he with h₁|h₁
      · exact h₁ _
      · exact (hs (.inl ⟨i,.inl j⟩) ih).mpr (h₁ _)
  refine hs b ?_
  rcases b with (⟨i,j|j⟩|i)
  · exact iv i _
  · change Gauge.map _ 1 = _
    rw [map_one]
  · exact iv i _


private lemma twist_tiny {a b : A} (hab : b ∣ a ^ R.p)
    {g : Gauge R.n R.E (WittVector R.p A)}
    (hg : Gauge.map (modD R.p a) g = 1) :
    Gauge.map (modD R.p b) (Gauge.shiftMap R.σ (WittVector.map (pfrob A R.p)) g) = 1 := by
  have hm : MatFamily.map (modD R.p a) (matrix g - 1) = 0 := by
    rw [map_sub,map_one,← matrix_map,hg,map_one, sub_self]
  apply matrix_injective
  rw [map_one,matrix_map,matrix_shiftMap,← sub_eq_zero]
  have he : MatFamily.map (modD R.p b)
      (MatFamily.shiftMap R.σ (WittVector.map (pfrob A R.p)) (matrix g - 1)) = 0 := by
    ext e i j
    let z := (matrix g - 1) (R.σ.symm e) i j
    have hz : modD R.p a z = 0 := congrArg (fun m => m (R.σ.symm e) i j) hm
    change modD R.p b (WittVector.map (pfrob A R.p) z) = 0
    rw [modD_zero] at hz ⊢
    intro n
    rw [WittVector.map_digit]
    exact hab.trans (pow_dvd_pow_of_dvd (hz n) _)
  rwa [map_sub,map_one,map_sub,map_one] at he


lemma bit_eq (y : S.Matrices (WittVector R.p A)) :
    bits l y = decode (Matrices.map JetRing.of y) := by
  let w := Matrices.map (JetRing.of (l := l)) y
  suffices ∀ d, bits l y d = decode w d from funext this
  rintro ⟨⟨b,e,i,j⟩,n⟩
  have he : MatFamily.map JetRing.of (delta (decode w) b) =
      MatFamily.map (JetRing.of (l := l)) (matrix (y.block b) - 1) := by
    have eq := congrArg (fun u => matrix (Matrices.block u b)) (turn_decode w)
    change matrix (Matrices.block _ _) = _ at eq
    rw [matrix_block_turn] at eq
    rw [map_sub,map_one,← matrix_map,← Matrices.block_map]
    exact Eq.symm (sub_eq_iff_eq_add'.mpr eq.symm)
  let z := (matrix (y.block b) - 1) e i j
  have ht : JetRing.of (l := l) (raw (decode w) ⟨b,e,i,j⟩) = JetRing.of z :=
    congrArg (fun m => m e i j) he
  have hh := (JetRing.of_eq_iff ..).mp ht n.val (by simp)
  rw [← WittVector.digit_pow, ← WittVector.digit_pow, digit_raw,dite_eq_left n.isLt] at hh
  exact (powMulEquiv A (R.p ^ n.val)).injective hh.symm

omit [PerfectRing A R.p] [NeZero l] [ZeroCast A R.p] in
private lemma thin_all_pad (a : A) :
    (∀ b, thin a (pad v) b) ↔ ∀ d, a ∣ v d := by
  rw [thin_all]
  exact forall_congr' fun d => by rw [pad,dite_eq_right d.2]


/-- The wing coordinate projection of the flight detects parameter
depths. Assuming parameter depth initially corresponding to divisibility
by `a`, compare divisibility by any divisor of its p-th power. -/
lemma wing_depth {a b : A} (ha : ∀ d, a ∣ v d) (hab : b ∣ a ^ R.p) :
    (∀ d, b ∣ v d) ↔
    ∀ d : S.Wing l,
      b ∣ decode (Matrices.map JetRing.of
        (x⁻¹ * fly k (Gauge.shiftMap R.σ (WittVector.map (pfrob A R.p))) x h)) d.1 := by
  rw [← thin_all_pad, ← bit_eq, ← thin_all]
  have hf (i) : Gauge.map (modD R.p b) (Gauge.shiftMap R.σ (WittVector.map (pfrob A R.p))
      (crew (h.shave k) i).close) = 1 := by
    apply twist_tiny hab
    change Gauge.map _ (Actors.outgoing (crew (h.shave k) i)).last = _
    rw [outgoing_crew]
    exact roll_tiny (h.shave k)
      (shave_tiny k ((thin_all_pad a).mpr ha (.inr i)))
  exact march _ _ _ hf (fun _ => id) (fun _ => step k _ x h)

variable {a : A}

private def risethin (a : A) (z : S.Rung → A) (b : S.Block) : Prop :=
  ∀ (i : b.Idx) (h : Entry.Divided ⟨b,i⟩), a ∣ z ⟨_,h⟩

omit [PerfectRing A R.p] [ZeroCast A R.p] in
private lemma rise_tiny {z : S.Rung → A} {b} (hz : risethin a z b) :
    Gauge.map (modD R.p a) ((rise z).block b) = 1 := by
  apply matrix_injective
  rw [matrix_map,map_one,← sub_eq_zero]
  let f := modD R.p a
  have hh : MatFamily.map f (matrix ((rise z).block b) - 1) = 0 := by
    ext e i j
    change modD R.p a ((matrix ((rise z).block b) - 1) e i j) = 0
    rw [rise,shear_entry]
    split
    · next hd =>
        rw [modD,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
        exact map_dvd (WittVector.teichmuller R.p) (hz _ hd)
    · rw [map_zero]
  rwa [map_sub,map_one] at hh

private def fine (a : A) (w : S.Full l → A) (b : S.Block) : Prop :=
  ∀ (i : b.Idx) j, a ∣ w (⟨b,i⟩,j)

open _root_.WittVector Langlands.WittVector

omit [ZeroCast A R.p] in
private lemma d0 (x : WittVector R.p A) :
    constantCoeff x = x.digit 0 := by simpa using (x.digit_pow 0).symm

omit [ZeroCast A R.p] in
private lemma recover {b : S.Block} (z : S.Rung → A)
    (y : S.Matrices (WittVector R.p A)) (hy : fine a (bits l y) b)
    (he : Gauge.map (modD R.p a) (y.block b) =
      Gauge.map (modD R.p a) ((rise z).block b) *
      Gauge.map (modD R.p a) ((roll h).block b)) :
    risethin a z b := by
  let π := Ideal.Quotient.mk (Ideal.span {a})
  let g := π.comp (constantCoeff (p := R.p))
  have hπ t : π t = 0 ↔ a ∣ t :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have gy : Gauge.map g (y.block b) = 1 := by
    apply matrix_injective
    have hh : MatFamily.map g (matrix (y.block b) - 1) = 0 := by
      ext e i j
      change π (constantCoeff ((matrix (y.block b) - 1) e i j)) = 0
      rw [d0,hπ]
      exact hy (e,i,j) 0
    rwa [map_one,matrix_map,←sub_eq_zero,← map_one (MatFamily.map g),← map_sub]
  let m := (rise z).block b * (roll h).block b
  have ge : Gauge.map g (y.block b) = Gauge.map g m := by
    apply matrix_injective
    rw [← map_mul] at he
    ext e i j
    change π (constantCoeff (matrix (y.block b) e i j)) = π (constantCoeff (matrix m e i j))
    rw [← sub_eq_zero,← map_sub, ← map_sub,hπ,d0]
    have he' : modD R.p a (matrix (y.block b) e i j) =
        modD R.p a (matrix m e i j) :=
      congrArg (fun u => matrix u e i j) he
    rw [← sub_eq_zero,← map_sub,modD_zero] at he'
    exact he' 0
  let z' := -(teichmuller R.p ∘ z)
  have gr : Gauge.map g ((roll h).block b) = Gauge.map g ((shear z').block b) := by
    rw [gy] at ge
    change 1 = Gauge.map g (_ * _) at ge
    rw [map_mul] at ge
    have : (shear z').block b = ((rise z).block b)⁻¹ := by
      rw [shear_neg]
      exact congrFun (map_inv Matrices.equiv _) b
    rw [this,map_inv,eq_inv_iff_mul_eq_one]
    exact mul_eq_one_comm.mpr ge.symm
  have gm : MatFamily.map g (delta (pad v) b) =
      MatFamily.map g (matrix ((shear z').block b)-1) := by
    rw [← map_delta_mat g h,gr,map_sub,map_one]
    rfl
  rintro ⟨e,i,j⟩ hd
  have gm' : π (constantCoeff (raw (pad v) ⟨b,e,i,j⟩)) =
      π (constantCoeff ((matrix ((shear z').block b)-1) e i j)) :=
    congrArg (fun u => u e i j) gm
  rw [d0,digit_raw,dite_eq_left (NeZero.pos l),pad,dite_eq_left ⟨hd,rfl⟩,
    map_zero,shear_entry,dite_eq_left hd] at gm'
  change 0 = π (constantCoeff (-teichmuller _ _)) at gm'
  rw [map_neg,map_neg] at gm'
  simpa [hπ] using gm'.symm

omit [ZeroCast A R.p] in
private lemma glide_equiv {b : S.Block} (z : S.Rung → A)
    (y : S.Matrices (WittVector R.p A))
    (he : Gauge.map (modD R.p a) (y.block b) =
      Gauge.map (modD R.p a) ((rise z).block b) *
      Gauge.map (modD R.p a) ((roll h).block b)) :
    (risethin a z b ∧ thin a (pad v) b) ↔ fine a (bits l y) b := by
  constructor
  · rintro ⟨hz,hv⟩
    rw [rise_tiny hz,roll_tiny h hv,one_mul] at he
    have gm : MatFamily.map (modD R.p a) (matrix (y.block b) - 1) = 0 := by
      rw [map_sub,map_one,← matrix_map,he,map_one,sub_self]
    rintro ⟨e,i,j⟩ d
    have : modD R.p a ((matrix (y.block b) - 1) e i j) = 0 :=
      congrArg (fun u => u e i j) gm
    exact (modD_zero _ _).mp this d
  intro hy
  have hz := recover h z y hy he
  rw [rise_tiny hz,one_mul] at he
  exact ⟨hz,(through h _ he.symm).mpr (fun i d _ => hy i d)⟩

omit [PerfectRing A R.p] [ZeroCast A R.p] in
private lemma risethin_all (a : A) (z : S.Rung → A) :
    (∀ i, a ∣ z i) ↔ ∀ b, risethin a z b :=
  ⟨fun hl _ _ _ => hl _, by rintro hr ⟨⟨b,i⟩,hd⟩; exact hr b i hd⟩

omit [PerfectRing A R.p] [ZeroCast A R.p] [NeZero l] in
private lemma fine_all (a : A) (w : S.Full l → A) :
    (∀ i, a ∣ w i) ↔ ∀ b, fine a w b :=
  ⟨fun hl _ _ _ => hl _, by rintro hr ⟨⟨b,i⟩,d⟩; exact hr b i d⟩

/-- Joint depth detection, for the whole chart (rungs followed by flight).
The hypothesis on `F` allows either omitted or shaved-positive close twist. -/
lemma joint_depth {a b : A} (ha : ∀ d, a ∣ v d) (hab : b ∣ a ^ R.p)
    (halt : F = 1 ∨ F = Gauge.shiftMap R.σ (WittVector.map (pfrob A R.p)))
    (z : S.Rung → A) :
    ((∀ i, b ∣ z i) ∧ ∀ d, b ∣ v d) ↔
    ∀ d : S.Full l, b ∣ decode (Matrices.map JetRing.of
      (x⁻¹ * fly k F (x * rise z) h)) d := by
  rw [← bit_eq, fine_all,risethin_all,← thin_all_pad,← forall_and]
  refine march k F h ?_ (fun _ => And.right) ?_
  · intro i
    rcases halt with rfl|rfl
    · simp
    apply twist_tiny hab
    change Gauge.map _ (Actors.outgoing (crew (h.shave k) i)).last = _
    rw [outgoing_crew]
    exact roll_tiny (h.shave k)
      (shave_tiny k ((thin_all_pad a).mpr ha (.inr i)))
  intro p hp
  refine glide_equiv h z _ ?_
  change Gauge.map _ (Matrices.equiv
    (x⁻¹ * ((inlets k F h)⁻¹ * (x * rise z) * _)) p) = _
  simp only [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply]
  change Gauge.map (modD R.p b) (Matrices.equiv (inlets k F h) p) = 1 at hp
  rw [hp,inv_one,one_mul,mul_assoc,inv_mul_cancel_left]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment
