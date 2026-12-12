module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Transmission
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Readout
import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.StableCore
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

/-!
# Broadcasting to full blocks

We construct a Broadcast and Link by pulling back from the thermal engine
along the full-block model, given the readout for the displacement bound.
We then construct actions on the broadcast states by permuting blocks;
permutations can be specified on **words** (functions on the site set),
and there is no requirement that they come from an alphabet permutation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Presentation DyadicLimit

variable {ι : Type} {w : ThermalScale ι}

namespace Pattern

variable (P : Pattern w)

/-- Block unit. -/
def zipEmpty : unitR ⇝ P.block Unit :=
  MatrixIso.perm fun _ =>
    { toFun := fun _ _ => ()
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def model : Model (ThermalReg w) where
  c := √(Real.log P.k)
  pos := Real.sqrt_pos_of_pos P.log_pos
  obj := P.block
  map := P.embed
  zip := P.zip
  nil := P.zipEmpty
  map_id _ _ := by door!; intros; rfl
  map_symm _ := by door!; intros; rfl
  map_trans _ _ := by door!; intros; rfl
  map_par _ _ := by door!; intros; rfl
  map_swap _ _ _ _ := by door!; intros; rfl
  map_assoc _ _ _ _ _ _ := by door!; intros; rfl
  map_left _ _ := by door!; intros; rfl
  map_right _ _ := by door!; intros; rfl
  map_shuttle _ _ _ _ := by door!; intros; rfl

theorem control (E : ThermalSystem w) {X Y : Type} [Alphabet X] [Alphabet Y]
    (f : X → Equiv.Perm Y) {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    run (P.embed (byKey f)) (run (P.zip X Y) (P.ghz E X a b ⊠ P.ghz E Y c d)) =
      run (P.zip X Y) (P.ghz E X a b ⊠ P.ghz E Y c d) := by
  let e i := (P.zipEquiv X Y i).trans
    ((P.embedEquiv (byKey f) i).trans (P.zipEquiv X Y i).symm)
  have h : P.zip X Y ⨟ P.embed (byKey f) = MatrixIso.perm e ⨟ P.zip X Y := by
    door!
    intros
    rfl
  rw [← run_seq, h, run_seq]
  exact congrArg _ (E.ghz_ctrl e (fun _ _ => rfl) (P.warm_block X) (P.warm_block Y)
    (P.kmul hac) (P.kmul hcd) (P.kmul hdb))

theorem model_dist (E : ThermalSystem w) {X : Type} (x y : P.model.St E.state X) :
    dist x y ^ 2 = dist x.val y.val ^ 2 * Real.log P.k := by
  rw [Model.dist_st, mul_comm, mul_pow]
  exact congrArg _ (Real.sq_sqrt P.log_pos.le)

def broadcast (E : ThermalSystem w) (R : Readout E P) : Broadcast where
  S := P.model.St E.state
  alphabet x := x.ok
  ghz X _ a b := ⟨P.ghz E X a b⟩
  dist_ghz_sq X _ _ _ _ _ hab hcd :=
    (P.model_dist E ..).trans (P.dist_ghz_sq E X hab hcd)
  ghz_prod X Y _ _ _ _ h := Model.St.ext (P.ghz_prod E X Y h)
  run_ghz e _ _ h := Model.St.ext (P.run_embed_ghz E e h)
  run_byKey_ghz f _ _ _ _ hac hcd hdb := Model.St.ext (P.control E f hac hcd hdb)
  dist_run_split_sq_le e _ _ _ hab hbc :=
    (P.model_dist E ..).trans_le (R.dist_run_split_sq_le e hab hbc)

def link (E : ThermalSystem w) (R : Readout E P) : Broadcast.Link E P (P.broadcast E R) where
  early := P.model.valEquiv E.state _
  dist_early _ _ := mul_comm _ _
  wMap_early := Model.wMap_val
  early_pack _ _ := rfl
  early_run _ _ := rfl
  early_ghz _ _ _ _ _ := rfl

/-! ## Word permutations -/

abbrev Shuffles (X : Type) :=
  ∀ i, Equiv.Perm (P.Sites i → X)

variable {P} {X Y : Type}

def parShuffles (f : P.Shuffles X) (g : P.Shuffles Y) : P.Shuffles (X × Y) := fun i =>
  let z : (P.Sites i → X × Y) ≃ (P.Sites i → X) × (P.Sites i → Y) :=
    Equiv.arrowProdEquivProdArrow ..
  z.trans (((f i).prodCongr (g i)).trans z.symm)

theorem parShuffles_apply (f : P.Shuffles X) (g : P.Shuffles Y)
    (i : ι) (z : P.Sites i → X × Y) (j : P.Sites i) :
    parShuffles f g i z j = (f i (Prod.fst ∘ z) j, g i (Prod.snd ∘ z) j) := rfl

def door [Alphabet X] (f : P.Shuffles X) : P.block X ⇝ P.block X :=
  MatrixIso.perm f

theorem door_par [Alphabet X] [Alphabet Y] (f : P.Shuffles X) (g : P.Shuffles Y) :
    door (parShuffles f g) = invG (P.zip X Y) ⨟ door f ⨷ door g ⨟ P.zip X Y := by
  door!
  intros
  rfl

theorem door_refl (P : Pattern w) (X : Type) [Alphabet X] :
    door (P := P) (X := X) (fun _ => Equiv.refl _) = idG := by
  door!
  intros
  rfl

def uniformShuffle (P : Pattern w) (e : X ≃ X) : P.Shuffles X := fun i =>
  Equiv.arrowCongr (Equiv.refl (P.Sites i)) e

theorem door_uniform [Alphabet X] (e : X ≃ X) :
    door (P.uniformShuffle e) = P.embed e := rfl

end Pattern

namespace Broadcast.Link

open Pattern Filter

variable {E : ThermalSystem w} {P : Pattern w} {B : Broadcast} (L : Link E P B)
  {X Y Z W : Type}

def button (f : P.Shuffles X) : B.IsometricAction X :=
  IsometricAction.extend fun [Alphabet X] => {
    push := L.act (door f)
    isometry := L.isometry_act _
    wet := L.wMap_act _
    fixed h := L.early.injective (by
      rw [early_act, L.early_ghz X h]
      exact P.run_perm_ghz E _ h)
  }

theorem push_def [Alphabet X] (f : P.Shuffles X) (x : B X) :
    (L.button f).push x = L.act (door f) x := rfl

theorem push_uniform (e : X ≃ X) (x : B X) :
    (L.button (P.uniformShuffle e)).push x = run e x := by
  let := B.alphabet x
  rw [push_def, door_uniform, act_embed]

theorem push_par (f : P.Shuffles X) (g : P.Shuffles Y) (x : B X) (y : B Y) :
    (L.button (parShuffles f g)).push (x ⊠ y) = (L.button f).push x ⊠ (L.button g).push y := by
  let := B.alphabet x
  let := B.alphabet y
  rw [push_def, push_def, push_def, door_par, act_par]

theorem push_run (f : P.Shuffles X) (g : P.Shuffles Y) (e : X ≃ Y)
    (h : ∀ i z, g i (e ∘ z) = e ∘ f i z) (x : B X) :
    (L.button g).push (run e x) = run e ((L.button f).push x) := by
  let := B.alphabet x
  let : Alphabet Y := Alphabet.of_equiv e
  have he : P.embed e ⨟ door g = door f ⨟ P.embed e := by
    door!
    exact h
  rw [push_def, push_def, ← L.act_embed, ← L.act_embed, ← act_seq, he, act_seq]

theorem push_join (f : P.Shuffles (X × Y)) (g : P.Shuffles (Z × W))
    (u : P.Shuffles ((X × Z) × (Y × W)))
    (h : ∀ i z, u i (Equiv.prodProdProdComm X Y Z W ∘ z) =
      Equiv.prodProdProdComm X Y Z W ∘ parShuffles f g i z)
    (x : B (X × Y)) (y : B (Z × W)) :
    (L.button u).push (join x y) = join ((L.button f).push x) ((L.button g).push y) := by
  rw [join, L.push_run _ _ _ h, push_par, join]

theorem push_commutation (f g u v : P.Shuffles X)
    (h : ∀ᶠ i in (w.U : Filter ι), ∀ z, f i (g i z) = u i (v i z)) (x : B X) :
    (L.button f).push ((L.button g).push x) = (L.button u).push ((L.button v).push x) := by
  let := B.alphabet x
  apply L.early.injective
  simp only [push_def, ← act_seq, early_act]
  apply E.run_congr
  unfold door
  erw [MatrixIso.perm_seq, MatrixIso.perm_seq]
  filter_upwards [h] with i hi
  exact congrArg _ (Equiv.ext hi :
    ((g i).trans (f i) : P.block X i ≃ P.block X i) = (v i).trans (u i))

theorem fixed_read (R : Readout E P) [Alphabet X] (f : P.Shuffles X) (g : X → Y)
    (h : ∀ i z z', g ∘ z = g ∘ z' → g ∘ f i z = g ∘ f i z')
    {b t : ℝ} (hb : b ≤ 0) (ht : 0 ≤ t) :
    (L.button f).push (L.early.symm (R.read g b 0 t)) = L.early.symm (R.read g b 0 t) := by
  apply L.early.injective
  rw [push_def, early_act, Equiv.apply_symm_apply]
  exact R.invariant g f (fun i z z' hz => congrFun (h i z z' (funext hz))) hb ht

end Broadcast.Link
end OAI.NumberTheory.Transcendence.Schanuel

/-!
# Replicas as site bits

This supplies the replica operations of ReplicaSwap by actual permutations of the
sites. The external copy index (Bool) and a site bit can be exchanged. This
is the fan. Turn just toggles a site bit (on one factor). The operations are
globally defined (identity for a bit out of range), satisfy the naturality
and product laws everywhere, and the switch and commutation identities
pointwise eventually for each relevant bit index.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Filter

variable {ι : Type} {w : Presentation.ThermalScale ι}

namespace DyadicLimit.SiteBits

open Pattern Broadcast

variable (P : Pattern w)

/-! ## Index permutations -/

def coord (i : ι) : P.Sites i ≃ (Fin (P.bits i) → Bool) :=
  Fintype.equivOfCardEq (by simp)

def toggled (n : ℕ) (i : ι) (j : P.Sites i) : P.Sites i :=
  if h : n < P.bits i then
    (coord P i).symm (Function.update (coord P i j) ⟨n, h⟩ (!(coord P i j ⟨n, h⟩)))
  else j

def spun (n : ℕ) (i : ι) (p : P.Sites i × Bool) : P.Sites i × Bool :=
  if h : n < P.bits i then
    ((coord P i).symm (Function.update (coord P i p.1) ⟨n, h⟩ p.2), coord P i p.1 ⟨n, h⟩)
  else p

lemma toggled_twice (n : ℕ) (i : ι) : Function.Involutive (toggled P n i) := by
  intro j
  by_cases h : n < P.bits i <;> simp [toggled, h, Function.update_idem]

lemma spun_twice (n : ℕ) (i : ι) : Function.Involutive (spun P n i) := by
  intro j
  by_cases h : n < P.bits i <;> simp [spun, h, Function.update_idem]

def step (n : ℕ) (i : ι) (p : P.Sites i × Bool) : P.Sites i × Bool :=
  (toggled P n i p.1, p.2)

lemma spun_not {n : ℕ} {i : ι} (h : n < P.bits i) (p : P.Sites i × Bool) :
    spun P n i (p.1, !p.2) = step P n i (spun P n i p) := by
  simp [step, spun, toggled, h, Function.update_idem]

lemma step_spun {m n : ℕ} {i : ι} (h : m ≠ n) (hm : m < P.bits i) (hn : n < P.bits i)
    (p : P.Sites i × Bool) :
    step P m i (spun P n i p) = spun P n i (step P m i p) := by
  have h' : (⟨m, hm⟩ : Fin (P.bits i)) ≠ ⟨n, hn⟩ := fun e => h (congrArg Fin.val e)
  simp only [step, spun, toggled, dite_eq_left hm, dite_eq_left hn, Equiv.apply_symm_apply,
    Function.update_of_ne h', Function.update_of_ne h'.symm, Function.update_comm h']

/-! ## Permutations of words -/

variable {P} {X Y : Type}

/-- View a paired word as recording the content of each cell. -/
def cell {S : Type} : (S → X × X) ≃ (S × Bool → X) :=
  (Equiv.arrowCongr (Equiv.refl S) (Equiv.boolArrowEquivProd X).symm).trans (Equiv.curry ..).symm

def fan (P : Pattern w) (n : ℕ) : P.Shuffles (X × X) := fun i =>
  cell.trans ((Equiv.arrowCongr (spun_twice P n i).toPerm (Equiv.refl X)).trans cell.symm)

def flip (P : Pattern w) (n : ℕ) : P.Shuffles X := fun i =>
  Equiv.arrowCongr (toggled_twice P n i).toPerm (Equiv.refl X)

def turn (P : Pattern w) (n : ℕ) : P.Shuffles (X × Y) :=
  parShuffles (flip P n) (fun _ => Equiv.refl _)

def double (P : Pattern w) (n : ℕ) : P.Shuffles ((X × Y) × (X × Y)) :=
  parShuffles (turn P n) (turn P n)

lemma cell_fan (n : ℕ) (i : ι) (z : P.Sites i → X × X) (p : P.Sites i × Bool) :
    cell (fan P n i z) p = cell z (spun P n i p) := by
  rw [fan, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

lemma cell_double (n : ℕ) (i : ι) (z : P.Sites i → (X × Y) × (X × Y))
    (p : P.Sites i × Bool) :
    cell (double P n i z) p = ((cell z (step P n i p)).1, (cell z p).2) := by
  rcases p with ⟨_, _|_⟩ <;> rfl

lemma cell_switch (i : ι) (z : P.Sites i → (X × Y) × (X × Y)) (p : P.Sites i × Bool) :
    cell (P.uniformShuffle (switch X Y) i z) p = ((cell z (p.1, !p.2)).1, (cell z p).2) := by
  rcases p with ⟨_, _|_⟩ <;> rfl

lemma cell_map {S : Type} (f : X → Y) (z : S → X × X) (p : S × Bool) :
    cell (Prod.map f f ∘ z) p = f (cell z p) := by
  rcases p with ⟨_, _|_⟩ <;> rfl

lemma fan_map (n : ℕ) (f : X → Y) (i : ι) (z : P.Sites i → X × X) :
    fan P n i (Prod.map f f ∘ z) = Prod.map f f ∘ fan P n i z := by
  apply cell.injective
  funext p
  rw [cell_fan, cell_map, cell_map, cell_fan]

lemma fan_weave (n : ℕ) (i : ι) (z : P.Sites i → (X × X) × (Y × Y)) :
    fan P n i (Equiv.prodProdProdComm X X Y Y ∘ z) =
      Equiv.prodProdProdComm X X Y Y ∘ parShuffles (fan P n) (fan P n) i z := by
  have h₁ := fan_map n Prod.fst i (Equiv.prodProdProdComm X X Y Y ∘ z)
  have h₂ := fan_map n Prod.snd i (Equiv.prodProdProdComm X X Y Y ∘ z)
  funext j
  exact (Equiv.prodProdProdComm X Y X Y).injective
    (Prod.ext (congrFun h₁.symm j) (congrFun h₂.symm j))

variable (P)

lemma fan_switch (n : ℕ) :
    ∀ᶠ i in (w.U : Filter ι), ∀ z : P.Sites i → (X × Y) × (X × Y),
      P.uniformShuffle (switch X Y) i (fan P n i z) = fan P n i (double P n i z) := by
  filter_upwards [P.tendsto_bits.eventually (eventually_gt_atTop n)] with i hn z
  apply cell.injective
  funext p
  rw [cell_switch, cell_fan, cell_fan, cell_fan, cell_double, spun_not P hn]

lemma fan_double {m n : ℕ} (h : m ≠ n) :
    ∀ᶠ i in (w.U : Filter ι), ∀ z : P.Sites i → (X × Y) × (X × Y),
      fan P n i (double P m i z) = double P m i (fan P n i z) := by
  filter_upwards [P.tendsto_bits.eventually (eventually_gt_atTop m),
    P.tendsto_bits.eventually (eventually_gt_atTop n)] with i hm hn z
  apply cell.injective
  funext p
  rw [cell_fan, cell_double, cell_double, cell_fan, cell_fan, step_spun P h hm hn]

/-! ## Assembly -/

variable {P} {E : ThermalSystem w} {B : Broadcast}

def fold (L : Link E P B) : B.ReplicaSwap where
  fan n := L.button (fan P n)
  turn n := L.button (turn P n)
  fan_run e x n := L.push_run _ _ _ (fan_map n e) x
  fan_join x y n := L.push_join _ _ _ (fan_weave n) x y
  turn_join x z n := L.push_join _ _ _ (fun _ _ => rfl) x z
  switch_fan x n := by
    rw [← L.push_uniform, ← L.push_par]
    exact L.push_commutation _ _ _ _ (fan_switch P n) _
  fan_turn {_ _} x {m n} h := by
    rw [← L.push_par, ← double, L.push_commutation _ _ _ _ (fan_double P h)]
    exact (L.button _).isometry.dist_eq _ _

def design (L : Link E P B) (R : Readout E P) : Design E P B where
  fold := fold L
  link := L
  readout := R
  fixed f n _ _ hb ht := L.fixed_read R _ _ (fun i z z' h => by
    rw [← fan_map n f, ← fan_map n f, h]) hb ht
  gate X _ n := by
    refine ⟨door (flip P n), fun Y _ x => ?_⟩
    change _ = (L.button (turn P n)).push x
    rw [L.push_def, turn, door_par, door_refl]

end DyadicLimit.SiteBits

public theorem TransmissionLaw.of_estimates (h : ReadoutLaw) : TransmissionLaw where
  exists_tr E P := by
    obtain ⟨R⟩ := h E P
    exact ⟨_, _, ⟨(DyadicLimit.SiteBits.design (P.link E R) R).transmission⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel
