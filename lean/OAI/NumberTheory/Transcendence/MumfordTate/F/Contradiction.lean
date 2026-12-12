module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Terminal
import OAI.NumberTheory.Transcendence.MumfordTate.F.FracGrid

/-!
# Comparing characteristic polynomials by two-step sensor

Final contradiction of the F argument, isolated from system data.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F.Frame


open Matrix Module Filter Arith

variable {T r : Type} [Fintype T] [DecidableEq T] [Fintype r] [DecidableEq r]
variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {R : Frame T r ℚ} {S : Frame T r K}

public abbrev arch {k : Type} [Field k] [Algebra k ℂ] (F : Frame T r k) : Frame T r ℂ :=
  F.base (algebraMap k ℂ)

/-- Budget for the obstruction, given a bound D for the degree of α. -/
public structure Ready (R : Frame T r ℚ) (K : IntermediateField ℚ ℂ) (D s H : ℕ) : Prop where
  pos : 0 < s
  two : 2 ≤ H
  slots : Fintype.card r * D + (Fintype.card r + D) ≤ s
  mass : finrank ℚ K * D ≤ H
  wall : R.WallBudget s H

variable {D s H : ℕ} {α : ℂ}

public lemma exists_ready (R : Frame T r ℚ) (K : IntermediateField ℚ ℂ) (D : ℕ) :
    ∃ s H, Ready R K D s H := by
  let s := Fintype.card r * D + (Fintype.card r + D) + 1
  obtain ⟨b,hb⟩ := R.wall_budget s
  let H := ⌈b⌉₊ + 2 + finrank ℚ K * D
  have bw : b ≤ H := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈b⌉₊ ≤ H by omega))
  exact ⟨s,H,by omega,by omega,by omega,by omega,hb H bw⟩

open IntermediateField in
private lemma field_budget (h : Ready R K D s H)
    (ha : IsIntegral ℚ α) (ha' : (minpoly ℚ α).natDegree ≤ D) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ α ∈ L ∧
      Often (1 / H) (· ∈ GK L) := by
  have := adjoin.finiteDimensional ha
  have : NumberField ℚ⟮α⟯ := NumberField.of_module_finite ℚ _
  let L := K ⊔ ℚ⟮α⟯
  refine ⟨L,inferInstance,le_sup_left,
    (show ℚ⟮α⟯ ≤ L from le_sup_right) (mem_adjoin_simple_self ℚ α),
    (Often.fixing L).mono ?_ fun _ => id⟩
  rw [← one_div (finrank ℚ L : ℝ)]
  apply one_div_le_one_div_of_le
  · exact_mod_cast (finrank_pos (R := ℚ) (M := L))
  · exact_mod_cast (finrank_sup_le K ℚ⟮α⟯).trans
      ((Nat.mul_le_mul_left _ ((adjoin.finrank ha).le.trans ha')).trans h.mass)

private lemma templates (h : Ready R K D s H)
    (ha : IsIntegral ℚ α) (ha' : (minpoly ℚ α).natDegree ≤ D) (S : Frame T r K) :
    ∃ (w : ℕ) (W : Matrix (T × Fin s) (Fin w) qbar)
      (Λ : Matrix (T × Fin s) (T × Fin s) qbar),
      W.rank = w ∧
      (W.map qbar.val).mulVecLin.range = S.arch.wall s ∧
      (Λ.map qbar.val).mulVecLin.range = (S.arch.jet α).ker ∧
      Often (1/H) fun σ => σ ∈ GK K ∧ W.map σ = W ∧ Λ.map σ = Λ := by
  obtain ⟨L, _, hL, hx, ho⟩ := field_budget h ha ha'
  let F := S.base (IntermediateField.inclusion hL).toRingHom
  obtain ⟨w,W,hW,hW'⟩ := F.exists_wall s
  obtain ⟨Λ,hΛ⟩ := F.exists_kernel ⟨α,hx⟩ s
  have hF : F.base L.val.toRingHom = S.arch := by
    unfold F arch
    rw [base_base]; rfl
  have collapse {m n : Type} (M : Matrix m n L) :
      (M.map (inclQbar L)).map qbar.val = M.map L.val.toRingHom := rfl
  refine ⟨w,W.map (inclQbar L),Λ.map (inclQbar L),
    (W.rank_map (inclQbar L).toRingHom).trans hW, ?_, ?_, ho.mono le_rfl fun σ hσ => ?_⟩
  · rw [collapse, wall_map _ hW', hF]
  · rw [collapse, kernel_map _ hΛ, hF]
    rfl
  have e := (mem_GK_iff_incl L).mp hσ
  exact ⟨GK_antitone hL hσ, Matrix.ext fun _ _ => e _, Matrix.ext fun _ _ => e _⟩

variable {p : Nat.Primes} {f : ℕ}

local notation "gm" => GeneralLinearGroup.map

private lemma rank_stretch {E E' : Type} [Field E] [Field E']
    (u : qbar →+* E) (v : E →+* E') (ν : qbar →+* E')
    (h : ∀ x, v (u x) = ν x)
    {w : ℕ} (W : Matrix (T × Fin s) (Fin w) qbar)
    (Λ : Matrix (T × Fin s) (T × Fin s) qbar)
    (A : GL T E) :
    ((W.map ν).fromCols ((stagger s (gm v A)).val * Λ.map ν)).rank =
    ((W.map u).fromCols ((stagger s A).val * Λ.map u)).rank := by
  have collapse {m n : Type} (M : Matrix m n qbar) :
      M.map ν = (M.map u).map v := Matrix.ext fun _ _ => (h _).symm
  rw [collapse, collapse, ← map_stagger]
  have hv (g : GL (T × Fin s) E) : (gm v g).val = g.val.map v := rfl
  rw [hv, ← Matrix.map_mul, rank_fromCols_map]

public abbrev cp (p : Nat.Primes) : PadicAlgCl p →+* ℂ_[p] := algebraMap _ _

variable {ι : qbar →+* PadicAlgCl p} {j : PadicAlgCl p →+* ℂ}
variable {A : GL T (PadicAlgCl p)} {U : GL r ℂ}

omit [NumberField K] in
private lemma jitter (hs : 0 < s)
    (hj : ∀ x, j (ι x) = x)
    (hA : S.arch.Passes S.arch (gm j A ^ f) U)
    {w : ℕ} {W : Matrix (T × Fin s) (Fin w) qbar}
    {Λ : Matrix (T × Fin s) (T × Fin s) qbar}
    (hw : W.rank = w)
    (hW : (W.map qbar.val).mulVecLin.range = S.arch.wall s)
    (hΛ : (Λ.map qbar.val).mulVecLin.range = (S.arch.jet α).ker) :
    ∃ a : ℕ,
      w + a + (S.arch.c * U.val).charpoly.rootMultiplicity α ≤
        Fintype.card (T × Fin s) ∧
      ∃ (Y : Matrix (T × Fin s) (Fin a) ℂ_[p])
        (L : Matrix (Fin w ⊕ Fin a) (T × Fin s) ℂ_[p]),
        (stretches s f (gm (cp p) A)).val * Λ.map ((cp p).comp ι) =
          (W.map ((cp p).comp ι)).fromCols Y * L := by
  rw [stretches_eq, ← map_pow]
  let X := W.map ((cp p).comp ι)
  let Z := (stagger s (gm (cp p) (A ^ f))).val * Λ.map ((cp p).comp ι)
  have hd : X.rank ≤ (X.fromCols Z).rank :=
    (X.fromCols Z).rank_submatrix_le id Sum.inl
  refine ⟨_ - X.rank, ?_, augment_of_rank X Z _ (Nat.add_sub_of_le hd).ge⟩
  have hX : w + ((X.fromCols Z).rank - X.rank) = (X.fromCols Z).rank :=
    (congrArg (· + _) ((W.rank_map _).trans hw).symm).trans (Nat.add_sub_of_le hd)
  rw [hX]
  dsimp only [X,Z]
  rw [rank_stretch ι (cp p) _ (fun _ => rfl),
    ← rank_stretch ι j qbar.val.toRingHom hj, map_pow]
  exact hA.collapse hs hW hΛ

variable {P : GL T ℂ} {Q : GL r ℂ}
variable {ρ : GQ →* GL T ZHat} {g : GQ}
variable {ℓ : Nat.Primes} {B : GL r ℚ_[ℓ]}

private lemma exists_level (hℓ : ℓ ≠ p)
    {I E : Type} [Fintype I] [Fintype E] (x : I → E → ℚ_[ℓ]) :
    ∃ n : ℕ, 0 < n ∧ p.val.Coprime n ∧ n • (fun i => frac ℓ (x i)) = 0 := by
  have hp : (1 : ℝ) < ℓ.val := by exact_mod_cast ℓ.prop.one_lt
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ‖x‖ hp
  refine ⟨ℓ.val^N, pow_pos ℓ.prop.pos _, Nat.Coprime.pow_right _ ?_, funext fun i => ?_⟩
  · exact (Nat.coprime_primes p.prop ℓ.prop).mpr fun e => hℓ (Subtype.ext e.symm)
  exact (frac_torsion ..).mpr ((norm_le_pi_norm x i).trans hN.le)

/-- Key charpoly comparison. In the application:
* `P,Q` comparison matrices big and small spaces respectively;
* `R,S` Betti and dR framings of the small space as a subquotient
  of the big one, equipped with endomorphisms `.c` of the smaller space;
* `A` absolute crystal on big space, `g` absolute geometric Frobenius;
* exponents `f` the residue degree;
* `U,B` the relative operators, both on the small space;
* `i` an **arbitrary** ℓ-adic embedding into ℂ.
Here only the sensor protocol bound connects A with g. -/
public theorem compare (h : Ready R K D s H)
    (hc : R.arch.Passes S.arch P Q)
    (hj : ∀ x, j (ι x) = x)
    (hA : S.arch.Passes S.arch (gm j A ^ f) U)
    (hd : ∀ α, (S.arch.c * U.val).charpoly.IsRoot α →
      IsIntegral ℚ α ∧ (minpoly ℚ α).natDegree ≤ D)
    (hp : ProtocolBound s f H P ρ ((cp p).comp ι) (gm (cp p) A) g)
    (hℓ : ℓ ≠ p)
    (hG : ∀ σ ∈ GK K, ∃ Z,
      (R.pad ℓ).Passes (R.pad ℓ) (loc ℓ (ρ σ)) Z)
    (hB : (R.pad ℓ).Passes (R.pad ℓ) (loc ℓ (ρ g ^ f)) B)
    (i : ℚ_[ℓ] →+* ℂ) :
    (S.arch.c * U.val).charpoly = ((R.pad ℓ).c * B.val).charpoly.map i := by
  let := i.toAlgebra
  rw [← charpoly_map]
  refine charpoly_eq_of_mult _ _ fun α hroot => le_of_not_gt fun hlt => ?_
  obtain ⟨ha,ha'⟩ := hd α hroot
  obtain ⟨w,W,Λ,hw,hW,hΛ,ho⟩ := templates h ha ha' S
  obtain ⟨a,hwa,hspan⟩ := jitter h.pos hj hA hw hW hΛ
  have hwam := lt_of_lt_of_le (Nat.add_lt_add_left hlt (w+a)) hwa
  have two : (2 : ℝ) ≤ H := by exact_mod_cast h.two
  have hale := ha.tower_top (A := ℚ_[ℓ])
  have dpos := minpoly.natDegree_pos hale
  obtain ⟨b,hb,hb',hr⟩ := exists_factor_rank ((R.pad ℓ).c * B.val) hale
  obtain ⟨C, -, hcand⟩ :=
    R.good_fraction ha hb' hb rfl ha' h.slots hc hΛ (one_le_two.trans two)
  have ht := terminal_fraction h.pos hwam dpos h.wall two hc hW hB hr C
  obtain ⟨N,htN,hpN⟩ := (ht.and ((tendsto_scale ℓ dpos).eventually hp)).exists
  obtain ⟨I,inst,x,t,hx,hx',hicard,hgood⟩ := hcand N
  obtain ⟨n,hn,hn',hnx⟩ := exists_level hℓ x
  refine hpN ⟨n,I,inst,_,Λ,t,hn,hn',hicard,hnx,hgood,w,a,W,
    (Nat.le_add_right ..).trans_lt hwam, hspan, ho.mono le_rfl fun σ hσ =>
      ⟨hσ.2.2, ho.mono le_rfl fun τ hτ => ⟨hτ.2.1, ?_⟩⟩⟩
  obtain ⟨_,hz⟩ := hG σ hσ.1
  obtain ⟨_,hz'⟩ := hG τ hτ.1
  rw [stretches_eq]
  exact htN I x hx hx' _ _ _ _ hz hz'

end OAI.NumberTheory.Transcendence.MumfordTate.F.Frame
