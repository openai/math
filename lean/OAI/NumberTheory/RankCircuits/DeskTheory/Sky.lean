module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Hush
public import OAI.NumberTheory.RankCircuits.DeskTheory.Sweep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open NumberField Filter Spectrum
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene} {α β : Type}
variable {p : Nat.Primes}

variable {P : Setup K S} {I J : Type}

namespace Fieldwork


open Real
variable {x : Desk P α} {e : I → Entry K} {f : J → α → 𝓞 K}

lemma width_exists [Finite α] [Finite J] (f : J → α → 𝓞 K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, Width (f j) B := by
  let g (z : J × Arch K × α) := ‖z.2.1 (f z.1 z.2.2)‖
  obtain ⟨m,h⟩ := (Set.finite_range g).bddAbove
  refine ⟨max 0 m,le_max_left _ _, ?_⟩
  intro j σ a
  exact (h (Set.mem_range_self (j,σ,a))).trans
    ((le_max_right _ _).trans (add_one_le_exp _ |>.trans' (by linarith)))

variable [IsGalois ℚ K] [WAPI] [DeskTheory.Laws P] [Fintype J]

lemma tour {A : Type} [Fintype A]
    {b : A → Band} {σ : Gal(K/ℚ)} {r d B ε : ℝ}
    (q : ∀ i, Offer P e (b i) σ r)
    (rate : ∀ i, d ≤ r - (B+1)/(b i).a)
    (err : ∀ i, Fintype.card J * (100 * Real.exp (-1)/(b i).a) ≤ ε)
    (vine : Vineyard e x f) (hB : 0 ≤ B) (width : ∀ j, Width (f j) B) :
    ∃ y h, Move x y d (Fintype.card A * ε) h ∧
      ∀ i j, y.Tag (b i) (hue σ ∘ f j) := by
  classical
  suffices ∀ s : Finset A, ∃ y h, Move x y d (s.card * ε) h ∧
      ∀ i ∈ s, ∀ j, y.Tag (b i) (hue σ ∘ f j) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x,0,by simpa using Move.refl x d,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,h,m,ty⟩ := ih
    obtain ⟨z,n,tz⟩ := Offer.collection (q i) (m.keep vine) hB width le_rfl (rate i)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine ⟨z, _, m.trans (n.mono (err i) le_rfl),?_⟩
    intro l hl j
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact tz j
    · exact n.tag (ty l hl j)

variable [PrismAPI] [Fintype I]

lemma at_rate (pnt : PNT.Basic) (sep : Separate e)
    (vine : Vineyard e x f) (inj : Separates f)
    {d : ℝ} (lt : d < mu e) :
    d * x.e ≤ x.ht := by
  obtain ⟨r,dr,hr⟩ := exists_between lt
  obtain ⟨p,late⟩ := Pitch.sky_palette pnt P sep hr
  have := x.finite
  let src := Sweep.prime (Nat.card Gal(K/ℚ)) (by exact_mod_cast Nat.card_pos) pnt
    (fun v => Unram K v ∧ Distinct f v)
    ((cofinite_unram K).and (distinct_cofinite inj))
  obtain ⟨σ,v,A,fin,cover⟩ := src.cover p.δ p.depth (fun t σ => Offer P e (p.tube t) σ r) late
  obtain ⟨B,hB,width⟩ := width_exists f
  let := Fintype.ofFinite A
  have lim : Tendsto (fun ε : ℝ => x.ht + Fintype.card A * ε) (𝓝[>] 0) (𝓝 x.ht) := by
    simpa using (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
      from tendsto_id'.mpr nhdsWithin_le_nhds).const_mul (Fintype.card A:ℝ)).const_add x.ht)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε (pos : 0 < ε)
  have ev : ∀ᶠ t : ℝ in atTop, d ≤ r - (B+1)/exp t := by
    have g := ((tendsto_const_nhds (x := B+1)).div_atTop tendsto_exp_atTop).const_sub r
    rw [sub_zero] at g
    exact g.eventually (le_mem_nhds dr)
  have err : ∀ᶠ t : ℝ in atTop, Fintype.card J * (100 * exp (-1)/exp t) ≤ ε := by
    have g := ((tendsto_const_nhds (x := 100 * exp (-1))).div_atTop tendsto_exp_atTop).const_mul
      (Fintype.card J:ℝ)
    rw [mul_zero] at g
    exact g.eventually (ge_mem_nhds pos)
  obtain ⟨M,big⟩ := eventually_atTop.mp (ev.and err)
  obtain ⟨t,ht,c⟩ := cover M
  obtain ⟨y,h,m,tags⟩ := tour (fun i => (ht i).2)
    (fun i => (big _ (ht i).1).1) (fun i => (big _ (ht i).1).2)
    vine hB width
  have hy := extinct tags v.property.1 (v.property.2.hue σ) c
  have pay := m.ht
  rw [hy,sub_zero] at pay
  linarith only [pay, y.ht_nonneg]

lemma high_sep (pnt : PNT.Basic) (sep : Separate e)
    (vine : Vineyard e x f) (inj : Separates f) :
    mu e * x.e ≤ x.ht :=
  le_of_tendsto ((show Tendsto id (𝓝[<] (mu e)) (𝓝 (mu e)) from
    tendsto_id'.mpr nhdsWithin_le_nhds).mul_const x.e)
    (eventually_mem_nhdsWithin.mono fun _ h => at_rate pnt sep vine inj h)

omit [PrismAPI] [DeskTheory.Laws P] [Fintype I] [Fintype J] in
lemma image_vine {f : α → J → 𝓞 K} (vine : Vineyard e x (Function.swap f))
    {y} (im : Image x f y) :
    Vineyard e y (fun j a => a.val j) :=
  fun i j => carry_tagged (im.carry.comp (fun z => z j)) (vine i j)

lemma high (pnt : PNT.Basic) (sep : Separate e) {f : α → J → 𝓞 K}
    (vine : Vineyard e x (Function.swap f)) :
    mu e * x.H f ≤ x.ht := by
  obtain ⟨y,im⟩ := Grading.image x f
  rw [← im.e]
  exact (high_sep pnt sep (image_vine vine im) Subtype.val_injective).trans im.ht

end Fieldwork

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
