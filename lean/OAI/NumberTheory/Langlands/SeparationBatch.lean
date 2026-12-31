module

public import OAI.NumberTheory.Langlands.WordLens
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Subdivide requested slots in batches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArrayLens

variable {I J K : Type*} [Finite I] [Finite J] [Finite K]

theorem exists_of_card (h : Nat.card I ∣ Nat.card J) : Nonempty (ArrayLens I J) := by
  obtain ⟨k,h⟩ := h
  have : Nat.card J = Nat.card (Fin k × I) := by simp [h, Nat.card_prod, mul_comm]
  let f := Fintype.ofFinite I
  let f := Fintype.ofFinite J
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  exact ⟨split (Fintype.equivOfCardEq this)⟩

theorem interpolate [Nonempty I] (p : ArrayLens I J) (q : ArrayLens I K)
    (h : Nat.card J ∣ Nat.card K) : ∃ r : ArrayLens J K, p.trans r = q := by
  rw [Nat.card_congr p.cut, Nat.card_congr q.cut, Nat.card_prod, Nat.card_prod,
    mul_dvd_mul_iff_right (Nat.card_pos (α:=I)).ne'] at h
  obtain ⟨r⟩ := exists_of_card h
  refine ⟨(ofEquiv p.cut).trans ((r.prod (whole _)).trans (ofEquiv q.cut.symm)), ?_⟩
  have he : p.trans (ofEquiv p.cut) = right .. := by
    ext j i : 1
    obtain ⟨j,rfl⟩ := p.cut.surjective j
    rw [trans_put, ofEquiv_get, ofEquiv_put, Equiv.symm_apply_apply]
    simp
  rw [← trans_assoc, he, ← trans_assoc, right_prod, whole_trans]
  rfl

end ArrayLens

namespace Separation.Batch

open ArrayLens

variable {k L d n m s t : ℕ}

abbrev Grouping (k L d : ℕ) := ArrayLens (Words d k) (Bits L)

theorem exists_grouping (h : k*d ≤ L) : Nonempty (Grouping k L d) := by
  apply exists_of_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_bits, card_words]
  exact pow_dvd_pow _ h

variable (b : Grouping k L d)

def ix (h : n*k=t) : Fin n × Fin k ≃ Fin t :=
  finProdFinEquiv.trans (finCongr h)

private theorem ix_val (h : n*k=t) (i : Fin n) (j : Fin k) :
    (ix h (i,j)).val = j.val + k * i.val := rfl

def bundle (h : n*k=t) : ArrayLens (Words d t) (Words L n) where
  get x l := b.get (x ((ix h).symm l).1) ((ix h).symm l).2
  put x y i := b.put (x i) (fun j => y (ix h (i,j)))
  get_put x y := by funext l; simp
  put_get x := by funext i; simp
  put_put x y z := by funext i; simp

private theorem get_bundle (h : n*k=t) (x i j) :
    (bundle b h).get x (ix h (i,j)) = b.get (x i) j := by simp [bundle]

private theorem put_bundle (h : n*k=t) (x y i) :
    (bundle b h).put x y i = b.put (x i) (fun j => y (ix h (i,j))) := rfl

private theorem natural (h : n*k=s) (h' : m*k=t) (e : Fin n ↪ Fin m) (f : Fin s ↪ Fin t)
    (hf : ∀ i j, f (ix h (i,j)) = ix h' (e i, j)) :
    (bundle b h).trans (places e) = (places f).trans (bundle b h') := by
  apply ArrayLens.ext
  intro x y
  funext i
  rw [trans_put, trans_put, put_bundle]
  unfold places
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    rw [slots_put, put_bundle, slots_get]
    congr 1
    funext j
    rw [← hf, slots_put]
  · rw [slots_out _ _ _ hi]
    refine (b.put_get _).symm.trans ?_
    congr 1
    funext j
    rw [slots_out, get_bundle]
    rintro ⟨l,hl⟩
    obtain ⟨⟨i',j'⟩,rfl⟩ := (ix h).surjective l
    rw [hf] at hl
    exact hi ⟨_, congrArg Prod.fst ((ix h').injective hl)⟩

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
variable (F : WordFamily d E)

def pack : WordFamily L E :=
  fun n => (bundle b rfl).flag (F (n*k))

theorem pack_at (h : n*k=t) :
    pack b F n = (bundle b h).flag (F t) := by subst t; rfl

theorem pack_front (n m : ℕ) :
    front (pack b F) n m =
      (bundle b (Nat.add_mul n m k)).flag (front F (n*k) (m*k)) := by
  rw [front_eq, pack_at b F rfl, front_eq, place, place,
    ← flag_trans, ← flag_trans, natural b rfl (Nat.add_mul n m k) _ (Fin.castAddEmb _)]
  intro i j
  ext
  simp [ix_val]

theorem pack_back (n m : ℕ) :
    back (pack b F) n m =
      (bundle b (Nat.add_mul n m k)).flag (back F (n*k) (m*k)) := by
  rw [back_eq, pack_at b F rfl, back_eq, place, place,
    ← flag_trans, ← flag_trans, natural b rfl (Nat.add_mul n m k) _ (Fin.natAddEmb (n*k))]
  intro i j
  ext
  simp [ix_val]
  ring

open Filter MeasureTheory ProbabilityTheory

variable [QLinear C]

/-- Conditions on the small-slot representative family over the required ranges. -/
def Row (k N n : ℕ) (ε : ℝ) (S : ∀ t, Finset (Gate d t))
    (F : WordFamily d E) : Prop :=
  levyProkhorovDist (F (n*k)).nlaw (gaussianReal 0 n) ≤ ε ∧
  |(F (n*k)).nd2 0 ^ 2 - n| ≤ ε ∧
  (front F (n*k) 1).nd2 (F (n*k+1)) ≤ ε/3 ∧
  (∀ g ∈ S (n*k+1), (F (n*k+1)).moved2 g ≤ ε/3) ∧
  ∀ m ≤ N,
    levyProkhorovDist ((front F (n*k) (m*k)).npairLaw (back F (n*k) (m*k)))
      ((gaussianReal 0 n).prod (gaussianReal 0 m)) ≤ ε ∧
    (front F (n*k) (m*k) + back F (n*k) (m*k)).nd2 (F (n*k+m*k)) ≤ ε

def MicroAt (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    (N t k d : ℕ) (ε : ℝ) : Prop :=
  ∀ S : ∀ n, Finset (Gate d n), (∀ n, (S n).card ≤ t) →
    ∃ E : C, ∃ F : WordFamily d E,
      0 < len C E ∧ (∀ n, (F n).Bounded) ∧ ∀ n ≤ N, Row k N n ε S F

variable {N : ℕ}

private theorem table (hk : 0 < k)
    (hr : ∀ n ≤ N, n * L ≤ (n*k+1)*d)
    (S : ∀ n, Finset (Gate L n)) (hs : ∀ n, (S n).card ≤ t) :
    ∃ T : ∀ m, Finset (Gate d m), (∀ m, (T m).card ≤ t) ∧
      ∀ n ≤ N, ∃ r : ArrayLens (Words L n) (Words d (n*k+1)),
        (bundle b rfl).trans r = places (Fin.castAddEmb 1) ∧
        ∀ g ∈ S n, r.mat g ∈ T (n*k+1) := by
  classical
  let Q (n : ℕ) (s : Finset (Gate d (n*k+1))) :=
    ∃ r : ArrayLens (Words L n) (Words d (n*k+1)),
      (bundle b rfl).trans r = places (Fin.castAddEmb 1) ∧
      ∀ g ∈ S n, r.mat g ∈ s
  have h (m : ℕ) : ∃ s : Finset (Gate d m), s.card ≤ t ∧
      ∀ n ≤ N, ∀ e : m = n*k+1, Q n (e ▸ s) := by
    by_cases hit : ∃ n ≤ N, m = n*k+1
    swap
    · exact ⟨∅, by simp, fun n hn e => (hit ⟨n,hn,e⟩).elim⟩
    obtain ⟨n,hn,rfl⟩ := hit
    have hd : Nat.card (Words L n) ∣ Nat.card (Words d (n*k+1)) := by
      simp only [Nat.card_eq_fintype_card, card_words]
      exact pow_dvd_pow _ (hr n hn)
    obtain ⟨r,e⟩ := interpolate (bundle b rfl) (places (Fin.castAddEmb 1)) hd
    refine ⟨(S n).image r.mat, Finset.card_image_le.trans (hs n), ?_⟩
    intro n' _ h
    obtain rfl : n = n' := Nat.eq_of_mul_eq_mul_right hk (Nat.succ.inj h)
    exact ⟨r,e,fun g hg => Finset.mem_image_of_mem _ hg⟩
  choose T c h using h
  exact ⟨T,c,fun n hn => h _ n hn rfl⟩

variable {ε : ℝ}

theorem normalAt (hk : 0 < k) (hd : k*d ≤ L)
    (hr : ∀ n ≤ N, n * L ≤ (n*k+1)*d)
    (h : MicroAt C N t k d ε) : NormalAt C N t L ε := by
  obtain ⟨b⟩ := exists_grouping hd
  intro S hs
  obtain ⟨T,ct,rt⟩ := table b hk hr S hs
  obtain ⟨E,F,pos,fb,rows⟩ := h T ct
  refine ⟨E,pack b F,pos,?_,?_,?_,?_,?_,?_⟩
  · exact fun n => (fb _).flag _
  · intro n hn
    have he : (pack b F n).nlaw = (F (n*k)).nlaw :=
      (Sb.tileHom E (bundle b rfl).cut).nlaw_mapScore (by simp) ..
    rw [he]
    exact (rows n hn).1
  · intro n hn
    have he : (pack b F n).nd2 0 = (F (n*k)).nd2 0 :=
      (Sb.tileHom E (bundle b rfl).cut).nd2_mapScore_zero (by simp) ..
    rw [he]
    exact (rows n hn).2.1
  · intro n hn g hg
    obtain ⟨r,e,hm⟩ := rt n hn
    have he : r.flag (pack b F n) = front F (n*k) 1 := by
      rw [pack_at b F rfl, ← flag_trans, e, front_eq]; rfl
    rw [← Score.moved2, ← moved2_flag r, he]
    obtain ⟨-, -, hedge, small, -⟩ := rows n hn
    have hl : (front F (n*k) 1).L2 := (fb _).l2.tile _
    have h' := (abs_le.mp (Score.abs_moved2_sub hl (fb (n*k+1)).l2 (r.mat g))).2
    linarith [small _ (hm _ hg)]
  · intro n m hnm
    rw [pack_front, pack_back]
    have he := (Sb.tileHom E (bundle b (Nat.add_mul n m k)).cut).npairLaw_mapScore
      (by simp) (front F (n*k) (m*k)) (back F (n*k) (m*k))
    erw [he]
    exact ((rows n (by omega)).2.2.2.2 m (by omega)).1
  · intro n m hnm
    rw [pack_front, pack_back, ← flag_add, pack_at b F (Nat.add_mul n m k), nd2_flag]
    exact ((rows n (by omega)).2.2.2.2 m (by omega)).2

def UniformMicro (P : ClassPred) : Prop :=
  ∀ N t, ∀ ε > 0, ∃ k, 0 < k ∧ ∀ᶠ d in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      P C → MicroAt C N t k d ε

theorem uniformNormal {P : ClassPred} (h : UniformMicro P) : UniformNormal P := by
  intro N t ε he
  obtain ⟨k,hk,hk'⟩ := h N t ε he
  have lim : Tendsto (fun L => L / k) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (n*k)] with L hL using (Nat.le_div_iff_mul_le hk).mpr hL
  filter_upwards [lim.eventually hk', lim.eventually (eventually_ge_atTop (N*k))]
    with L hL hb
  intro C a m lc q P
  refine normalAt hk (Nat.mul_div_le L k) ?_ (hL C P)
  intro n hn
  have hr : n*(L%k) ≤ L/k := (Nat.mul_le_mul hn (Nat.mod_lt _ hk).le).trans hb
  linarith [congrArg (n * ·) (Nat.mod_add_div L k)]

end Separation.Batch
end OAI.NumberTheory.Langlands
