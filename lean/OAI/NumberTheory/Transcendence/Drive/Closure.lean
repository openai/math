module

public import OAI.NumberTheory.Transcendence.Drive.Algebra
public import OAI.NumberTheory.Transcendence.Drive.Scale
public import OAI.NumberTheory.Transcendence.Drive.Spectator
public import OAI.NumberTheory.Transcendence.Shared.ProdRightComm

/-!
# Finite direct sums of drive vertices

Product deck. Each summand efficiently realizes a gate acting on just
its component, leaving the other sheet registers as spectators. Compose
these gates, applying the readiness criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive
namespace Block

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι I : Type} {κ : I → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq I] [Fintype I]
variable [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)]
variable {n A : ℕ}
variable (e : (Σ i, κ i) ≃ ι) (V : ∀ i, Vertex K (κ i))
    (p : ℕ) (D : ∀ i, Deck K (κ i) n)

/-- Product deck, using scales enlarged by `p`. -/
@[implicit_reducible] def deck : Deck K ι n where
  H := ∀ i, (D i).H
  frame h := AGL.block e (fun i => (D i).frame (h i))
  gal :=
    { toFun := fun σ => Equiv.piCongrRight (fun i => (D i).gal σ)
      map_one' := by simp; rfl
      map_mul' := by intros; simp; rfl }
  move a := Equiv.piCongrRight (fun i => (D i).move (fun j => a (e ⟨i,j⟩)))
  threshold := Finset.univ.sup (fun i => (D i).threshold)
  tile B h := AGL.block e (fun i => (D i).tile (p*B) (h i))

lemma center (B : ℕ) (h : (deck e p D).H) :
    (deck e p D).center B h = AGL.block e (fun i => (D i).center (p*B) (h i)) := by
  unfold Deck.center
  simp only [deck, AGL.map_block]
  rw [← map_inv, ← map_mul]
  rfl

lemma widen {x : ℕ} (p : ℕ) (hx : 2 ≤ x*A) :
    x * (p*A) ≤ (x*A)^(p+1) := by
  rw [mul_left_comm]
  exact two_pow_expand p hx

lemma enlarged {p : ℕ} (hp : 1 ≤ p) (A : ℕ) : A ≤ p*A :=
  Nat.le_mul_of_pos_left _ hp

variable {V p D} {c : I → ℕ} {C : ℕ}

omit [DecidableEq I] in
lemma single_cost (h : (p+1) * (∑ i, c i) ≤ C) (i : I) :
    (p+1) * c i ≤ C := by
  apply le_trans _ h
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := c) (by simp) (Finset.mem_univ i))

lemma good [NeZero n] (hp : 1 ≤ p) (hA : 2 ≤ A)
    (h : ∀ i, (D i).Good (V i) (c i) (p*A))
    (hc : (p+1) * (∑ i, c i) ≤ C) :
    (deck e p D).Good (Vertex.block e V) C A where
  card := by
    have hbase := hA.trans (enlarged (NeZero.pos n) A)
    change Fintype.card (∀ i, (D i).H) ≤ _
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ i, (n*(p*A))^(c i) := Finset.prod_le_prod (fun i _ => (h i).card)
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact exp_expand (by omega) (widen p hbase) hc
  small := by
    intro B hB hBA k z
    change ((AGL.block e (fun i => (D i).tile (p*B) (k i))).coord z).natAbs ≤ _
    obtain hz|⟨i, y, hz⟩ := AGL.coord_block (R := ℤ) e z
    · rw [hz]; simp
    rw [hz]
    exact ((h i).small (hB.trans (enlarged hp B)) (Nat.mul_le_mul_left p hBA) _ _).trans
      (exp_expand (by omega) (two_pow_expand p hB) (single_cost hc i))
  frame_gal := by
    intro σ k
    rw [Vertex.block_galMod, ← AGL.block_linear]
    simp only [deck]
    rw [← map_mul]
    exact congrArg (AGL.block e) (funext fun i => (h i).frame_gal σ (k i))
  frame_move := by
    intro a k
    rw [AGL.shift_eq_block e]
    simp only [deck]
    rw [← map_mul]
    exact congrArg (AGL.block e)
      (funext fun i => (h i).frame_move (fun j => a (e ⟨i,j⟩)) (k i))
  move_add := by
    intro a b
    apply Equiv.ext
    intro k
    funext i
    exact DFunLike.congr_fun ((h i).move_add (fun j => a (e ⟨i,j⟩)) (fun j => b (e ⟨i,j⟩)))
      (k i)

lemma threshold_le {m : ℕ} :
    (deck e p D).threshold ≤ m ↔ ∀ i, (D i).threshold ≤ m := by
  simp [deck]

variable {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
    {ρ : AGL ι ℂ →* Matrix J J ℂ}

variable (p D) (i : I)

/-- Leave all other components as spectators. -/
def split : (deck e p D).State m J ≃
    (D i).State m J × (∀ k : {k // k ≠ i}, (D k).H) :=
  (Equiv.prodCongr
    ((Equiv.prodCongr (Equiv.piSplitAt i (fun k => (D k).H)) (.refl _)).trans
      (prodRightComm ..)) (.refl _)).trans (prodRightComm ..)

omit [DecidableEq J] [Fintype J] in
lemma entry {R : Type*} [Zero R] (M : Matrix ((D i).State m J) ((D i).State m J) R)
    (h' : (deck e p D).H) (b' j') (h : (deck e p D).H) (b j) :
    withSpectator (split e p D i) M ((h', b'), j') ((h, b), j) =
      if ∀ k, k ≠ i → h' k = h k then M ((h' i, b'), j') ((h i, b), j) else 0 := by
  rw [withSpectator_apply]
  exact if_congr (Iff.intro
      (fun hy k hk => congrFun hy ⟨k,hk⟩)
      (fun hy => funext fun k => hy k k.property))
    rfl rfl

variable {e p D i}
local notation "D'" => deck e p D
local notation "V'" => Vertex.block e V
local notation "τ" => Deck.terminal (deck e p D) (Vertex.block e V)

omit [DecidableEq J] [Fintype J] in
lemma covariant {M : Matrix ((D i).State m J) ((D i).State m J) qbar}
    (hM : (D i).Invariant M) :
    Covariant τ τ (withSpectator (split e p D i) M) := by
  rintro σ ⟨⟨h', b'⟩, j'⟩ ⟨⟨h, b⟩, j⟩
  have aux (u v) (k) : (D').gal σ u k = (D').gal σ v k ↔ u k = v k :=
    ((D k).gal σ).injective.eq_iff
  change _ = withSpectator _ _ (((D').gal σ h', b'), j') (((D').gal σ h, b), j)
  rw [entry, entry]
  simp only [aux]
  split
  · exact hM σ (h' i) _ _ (h i) _ _
  · exact map_zero _

lemma localized {B : ℕ} {M : Matrix ((D i).State m J) ((D i).State m J) ℂ}
    (hM : (D i).Localizes (V i) (ρ.comp (AGL.onBlock e i)) (p*B) M) :
    Localized ρ τ τ B (withSpectator (split e p D i) M) := by
  rintro ⟨h', b'⟩ ⟨h, b⟩
  by_cases hs : ∀ k, k ≠ i → h' k = h k
  · obtain ⟨z, hz, hz'⟩ := hM (h' i) b' (h i) b
    refine ⟨z, fun hne => ?_, ?_⟩
    · rw [center, center]
      congr 1
      funext k
      rcases eq_or_ne k i with rfl|hki
      · exact hz hne
      · simp [hs k hki]
    · have ht : (D').tile B h' * ((D').tile B h)⁻¹ =
          AGL.onBlock e i ((D i).tile (p*B) (h' i) * ((D i).tile (p*B) (h i))⁻¹) := by
        simp only [deck, AGL.onBlock_eq, ← map_inv, ← map_mul]
        congr 1
        funext k
        rcases eq_or_ne k i with rfl|hki
        · simp
        · simp [hs k hki, hki]
      rw [relative_terminal, ht, Vertex.onBlock_dR]
      ext j' j
      rw [Mobile.Layout.blk_apply, entry, ite_eq_left hs]
      exact hz' _ _
  · refine ⟨0, by simp, ?_⟩
    ext
    rw [Mobile.Layout.blk_apply, entry, ite_eq_right hs, zero_smul]
    rfl

lemma move_part (hm : ∀ k, (D k).move 0 = 1)
    (a : Cube ι A) (h' h : (D').H) :
    h' = (D').move (a.part e i) h ↔
      (∀ k, k ≠ i → h' k = h k) ∧ h' i = (D i).move (a.project e i).1 (h i) := by
  let g := (D').move (a.part e i) h
  have hg (k) : g k = (D k).move ((Pi.single i (a.project e i).1 : ∀ k, κ k → ℤ) k) (h k) := by
    change (D k).move (fun j => a.part e i (e ⟨k,j⟩)) (h k) = _
    simp only [Cube.part, AGL.vecBlock_apply]
  have hi : g i = (D i).move (a.project e i).1 (h i) := by simp [hg]
  have hk : ∀ k, k ≠ i → g k = h k := fun k hki => by simp [hg, hki, hm]
  change h' = g ↔ _
  constructor
  · rintro rfl; exact ⟨hk, hi⟩
  · rintro ⟨hs, hi'⟩
    funext k
    by_cases hki : k = i
    · rw [hki, hi, hi']
    · rw [hs k hki, hk k hki]

variable (e V p D ρ i)

lemma ideal (hm : ∀ k, (D k).move 0 = 1) (a : Cube ι A) :
    aimed ρ τ τ m ((D').shift (a.part e i)) =
      withSpectator (split e p D i)
        ((D i).ideal (V i) (ρ.comp (AGL.onBlock e i)) m (a.project e i).1) := by
  rw [aimed_shift]
  ext ⟨⟨h', b'⟩, j'⟩ ⟨⟨h, b⟩, j⟩
  rw [entry]
  simp only [Deck.ideal, of_apply, move_part hm, and_assoc, Cube.shift_part,
    Vertex.onBlock_dR, MonoidHom.comp_apply, ite_and]

variable {e V p D ρ}

omit [DecidableEq ι] [Fintype ι] [Fintype I]
    [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)] in
lemma part_bound (a : Cube ι A) (x : ι) : (a.part e i x).natAbs ≤ A := by
  obtain ⟨⟨k,j⟩, rfl⟩ := e.surjective x
  rw [Cube.part, AGL.vecBlock_apply]
  rcases eq_or_ne k i with rfl|h
  · rw [Pi.single_eq_same]
    exact (a.project e k).2 j
  · simp [h]

lemma run_one {H : ℝ} {cost : ℕ} (eng : Engine V' D' ρ p A m H)
    (hm : ∀ k, (D k).move 0 = 1)
    (hsize : ∀ a : Cube ι A, MatSmall ((m : ℝ)-1) (ρ ((V').dR (AGL.shift a.1))))
    (hcost : cost * m * Real.log ((n : ℝ) * d * ↑(p*A)) ≤ H)
    (g : Gate (V i) (D i) (ρ.comp (AGL.onBlock e i)) p cost (p*A) d m) :
    eng.Shifts 1 (fun a => a.part e i) := by
  let f (a : Cube ι A) : Cube (κ i) (p*A) :=
    ⟨(a.project e i).1, fun j => ((a.project e i).2 j).trans (enlarged eng.p_one A)⟩
  refine eng.atom (fun a => withSpectator (split e p D i) (g.mat (f a)))
    (fun _ => covariant (g.invariant _)) ?_ ?_ ?_ ?_
  · apply withSpectator_height
    exact ((matHeight_iff (A := g.mat)).mpr (g.height.trans hcost)).precomp f
  · intro a
    exact hsize ⟨_, part_bound i a⟩
  · intro a
    rw [ideal _ _ _ _ _ _ hm, withSpectator_map _ _ _ (map_zero _)]
    exact withSpectator_ref _ (g.ref (f a))
  · intro a B hB hBA ha
    have h := enlarged eng.p_one B
    obtain ⟨L, hL, hL'⟩ := g.loc (f a) (hB.trans h) (Nat.mul_le_mul_left p hBA)
      (fun j => (ha (e ⟨i,j⟩)).trans h)
    refine ⟨_, localized hL, ?_⟩
    rw [withSpectator_map _ _ _ (map_zero _)]
    apply withSpectator_loc
    simpa only [Nat.cast_mul] using hL'

lemma run_all {Q : Prop} [NeZero n]
    (s : Scale n d A C m) (hc : (p+1) * (∑ i, c i) ≤ C)
    (hsize : ∀ a : Cube ι A, MatSmall ((m : ℝ)-1) (ρ ((V').dR (AGL.shift a.1))))
    (works : ∀ i, (D i).Works (V i) Q p (c i) (p*A))
    (ht : (D').threshold ≤ m) (hρ : SmallRep d ρ)
    (eng : Engine V' D' ρ p A m (budget n d A C m)) :
    eng.Shifts ((1+1) * Fintype.card I) (fun a => a.1) := by
  simp_rw [show (fun a : Cube ι A => a.1) = (fun a => ∑ i, a.part e i) from
    funext fun a => (a.sum_part e).symm]
  refine Engine.shifts_sum (u := fun i a => a.part e i) (fun i => ?_)
  have hy := widen p s.two
  have hi := single_cost hc i
  obtain ⟨g⟩ := (works i).gate s.d_ge (s.expand hy hi) ((threshold_le e).mp ht i)
    (hρ.onBlock e i)
  refine run_one i eng ?_ hsize ?_ g
  · intro k
    simpa using ((works k).move_add 0 0).symm
  · have hn := s.n_ge
    have hd := s.d_ge
    have ha := s.a_ge
    have hp := eng.p_one
    exact s.pay (by positivity) (by exact_mod_cast hy) hi

theorem ready (e : (Σ i, κ i) ≃ ι) (V : ∀ i, Vertex K (κ i)) {Q : Prop}
    (hv : ∀ i, (V i).Ready Q) :
    (Vertex.block e V).Ready Q := by
  apply ready_of_runs ((1+1) * Fintype.card I)
  intro p hp
  choose c _ hc using fun i => hv i p
  obtain ⟨f, _, hf⟩ := (Vertex.block e V).bound_shift
  obtain ⟨t, ht⟩ := exists_nat_gt f
  let C := max ((p+1) * (∑ i, c i)) (t+2)
  have hleft : (p+1) * (∑ i, c i) ≤ C := le_max_left _ _
  have hright : t+2 ≤ C := le_max_right _ _
  refine ⟨C, by omega, ?_⟩
  intro n A _ hn hA
  choose D hd using fun i => hc i hn (hA.trans (enlarged hp A))
  refine ⟨deck e p D, good e hp hA (fun i => (hd i).toGood) hleft, ?_, ?_⟩
  · intro hQ
    exact Nat.eq_zero_of_le_zero ((threshold_le e).mpr fun i => ((hd i).quant hQ).le)
  · intro J _ _ ρ d m s hm hρ eng
    exact run_all s hleft (fun a => (hf hρ a).mono (s.shift_room ht.le hright)) hd hm hρ eng

end Block

theorem assemblyStepClosure : Closure :=
  closure_of_block (fun e V => Block.ready e V)

end OAI.NumberTheory.Transcendence.Drive
