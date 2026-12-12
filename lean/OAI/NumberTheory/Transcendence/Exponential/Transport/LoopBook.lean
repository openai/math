module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopBridge
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopLocalize

public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopEdges
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Shared.PowerGrade
/-!
# Loop drive: topological-algebraic input

Given a book and decks realizing it at each finite level, derives availability
of a paired drive. Uses the wires on commands (fixed loops), with bridges
going to the terminal basepoint and back.

* `Commands` generates the fixed excitation moves.
* `amp` packages the user's polynomial action.
* `Stage` arranges panels indexed by sheet and payload jet number; frames
  are repeated on jets. Reference gates are command wires (`gate`). Their
  `(δ,σ)` counterparts (`sent`) use the bridges, relabeling sheets by disk
  matching.
* Verify p-adic comparison via `linked_bridge`. For terminal localization,
  the wire condition already gives short moves at the terminal place, and
  by labelling they match terminal frames. Thus apply `terminal_of_window`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop

open Curves Matrix Kernel Filter

@[expose] public section

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
  {J : Type} [DecidableEq J] [Fintype J]
  (X : Pair K p J)

/-- Book of ideal loop actions over a track in the disk. -/
structure Book (ℓ : Nat.Primes) where
  G : Ground p
  T : Track G J
  x : G.V
  y : G.V
  left : πpath (G.z x) (G.z x) → GL J ℤ
  right : πpath (G.z y) (G.z y) → GL J ℤ
  iso (γ) : T.c.T γ = (dress X.left.P (left γ)).val
  iso' (γ) : T.c.T γ = (dress X.right.P (right γ)).val
  inverse (γ) : left γ.symm = (left γ)⁻¹
  back : T.B x y * T.B y x = 1
  twist (σ : qbar →+* ℂ_[p]) (z) :
    let m := ((X.tr⁻¹).val * T.B x y).map PowerSeries.C
    Commute m ((T.H z).map (PowerSeries.map σ)) ∧
    Commute m ((T.I z).map (PowerSeries.map σ))
  seed : J → ℤ
  fixed : Fixed X ℓ seed
  span : Submodule.span ℤ (Set.range (fun γ => (left γ).val *ᵥ seed)) = ⊤
  b : J → Grade
  C : ℕ
  pos : 0 < C
  growth : ∀ᶠ s : ℕ in atTop, ∀ γ (n : ℕ),
    (n : ℝ) ≤ (s : ℝ)^401 → Short s n γ → Upper b C s (right γ)
  F : IntermediateField ℚ ℂ
  finite : NumberField F
  disk (δ : GK K) : (δ : GQ) ∈ GK F → G.FinitePlace (leftEmb G.ρ δ)
  arch (δ σ : GK K) : (δ : GQ) ∈ GK F → (σ : GQ) ∈ GK F →
    G.Arch (rightEmb (σ * δ))

/-- Single sheet supply. -/
structure Deck (G : Ground p) where
  A : Cover G.L
  hc : IsCoveringMap (A.proj G.φ)
  deg_pos : 0 < A.deg
  split : (A.map G.emb).SplitBy (A.map G.emb)
  reg : (A.map G.emb).Regular
  unit : ‖(A.deg : ℂ_[p])‖ = 1
  connect {σ} (h : G.FinitePlace σ) (x y) : A.DiskConnected G.emb σ (G.pt x) (G.pt y)

namespace Deck
variable {G : Ground p} (D : Deck G)

abbrev Sheet (x : G.V) := D.A.Fiber G.emb (G.pt x)

def turn {x : G.V} {σ} (h : G.Arch σ) (γ : πpath (G.z x) (G.z x)) :
    Equiv.Perm (D.Sheet x) :=
  Cover.stepPerm D.hc h.emb (h.pt x) (h.pt x) γ

def join {σ} (h : G.FinitePlace σ) (x y) : D.Sheet x ≃ D.Sheet y :=
  (D.connect h x y).equiv

end Deck

variable {X} {ℓ : Nat.Primes}

structure Book.Labelling (P : Book X ℓ) (D : Deck P.G) (k : ℕ) where
  frame : D.Sheet P.x → GL J (ZMod (ℓ.val ^ k))
  left (i γ) : frame (D.turn P.G.arch γ i) = igl _ (P.left γ) * frame i
  right (δ σ : GK K) (hδ : (δ : GQ) ∈ GK P.F) (hσ : (σ : GQ) ∈ GK P.F) (i j γ) :
    D.turn (P.arch δ σ hδ hσ) γ (D.join (P.disk δ hδ) P.x P.y i) =
      D.join (P.disk δ hδ) P.x P.y j →
    X.passMod ℓ k δ σ * frame j = igl _ (P.right γ) * (X.passMod ℓ k δ σ * frame i)

def Book.Ready (P : Book X ℓ) : Prop :=
  ∃ e : ℕ, ∀ k, ∃ D : Deck P.G,
    D.A.deg ≤ (ℓ.val ^ k) ^ e ∧ Nonempty (P.Labelling D k)

def BookRule : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
    {J : Type} [DecidableEq J] [Fintype J]
    {X : Pair K p J} {ℓ} (P : Book X ℓ), P.Ready →
    Driveable (ι := J) P.G.ρ ℓ X 1 0 0

end

open scoped Classical Kronecker
open AGL.Tiling MatrixApprox PolyAction Groups
variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
  {J : Type} [DecidableEq J] [Fintype J] {X : Pair K p J} {ℓ : Nat.Primes}

structure Commands (P : Book X ℓ) where
  cmd : Type
  [finite : Fintype cmd]
  path : cmd → πpath (P.G.z P.x) (P.G.z P.x)
  inverse (i) : ∃ j, path j = (path i).symm
  span : Submodule.span ℤ (Set.range (fun i => (P.left (path i)).val *ᵥ P.seed)) = ⊤

attribute [instance] Commands.finite

lemma exists_commands (P : Book X ℓ) : Nonempty (Commands P) := by
  obtain ⟨S,hS,eqn⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (P.span.symm ▸ Module.Finite.fg_top)
  choose γ hγ using (fun i : S => hS i.property)
  let path := Sum.elim γ (fun i => (γ i).symm)
  refine ⟨⟨S ⊕ S, path, ?_, ?_⟩⟩
  · rintro (i|i)
    · exact ⟨.inr i,rfl⟩
    · refine ⟨.inl i,?_⟩
      change γ i = (γ i).symm.symm
      refine Quotient.inductionOn (γ i) ?_
      intro δ
      exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm δ).symm
  · refine top_unique ?_
    rw [← P.span,eqn]
    exact Submodule.span_mono fun x hx => ⟨.inl ⟨x,hx⟩,hγ _⟩

omit [DecidableEq J] [Fintype J] in
lemma ivec_zsmul (R : Type) [Ring R] (c : ℤ) (e : J → ℤ) :
    ivec R (c • e) = c • ivec R e := by ext; simp [ivec]

lemma fixed_zsmul {e : J → ℤ} (h : Fixed X ℓ e) (c : ℤ) : Fixed X ℓ (c • e) where
  left := by rw [ivec_zsmul,mulVec_smul,h.left]
  right := by rw [ivec_zsmul,mulVec_smul,h.right]
  tr := by rw [ivec_zsmul,mulVec_smul,h.tr]
  pass _ _ := by rw [ivec_zsmul,mulVec_smul,h.pass]

namespace Commands

variable {P : Book X ℓ} (C : Commands P)

abbrev g := P.left ∘ C.path

def cap : ℕ :=
  Fintype.card C.cmd + coordExponent (Fintype.card J) P.C + 1

lemma data {I : Type} {l : Filter I} (S : I → Scale ℓ)
    (h : Tendsto (fun i => (S i).s) l atTop) :
    ∀ᶠ i in l,
      (∀ j, (S i).Box 0 C.cap (C.g j)) ∧
      Excites X (S i) (ι := J) 1 0 0 C.cap C.g := by
  have hp : 0 < C.cap := by unfold cap; omega
  have hpow : Tendsto (fun i => (S i).s ^ C.cap) l atTop :=
    (tendsto_pow_atTop hp.ne').comp h
  apply Eventually.and
  · simp only [box_zero,eventually_all,eventually_and]
    exact fun _ => ⟨fun _ _ => hpow.eventually (eventually_ge_atTop _),
      fun _ _ => hpow.eventually (eventually_ge_atTop _)⟩
  · suffices ∀ᶠ i in l, ∀ j : J,
        CanExcite X (S i) 1 0 C.cap C.g (Pi.single j 1) from
      this.mono fun i low => ⟨low,fun j => by rw [pow_zero]; exact low j⟩
    apply eventually_all.mpr
    intro j
    obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (C.span.symm ▸ Submodule.mem_top (x := Pi.single j 1))
    have : ∀ᶠ i in l, ∀ a, (S i).InBox 0 C.cap (f a • P.seed) := by
      simp only [Scale.InBox,Pi.zero_apply,pow_zero,mul_one,eventually_all]
      exact fun _ _ => hpow.eventually (eventually_ge_atTop _)
    filter_upwards [this] with i hi
    refine ⟨C.cmd,inferInstance,by unfold cap; omega, _,fun _ => fixed_zsmul P.fixed _,
      hi, fun a => [a], fun _ => hp,?_⟩
    simp only [List.map_cons,List.map_nil,List.prod_singleton,one_mulVec,mulVec_smul]
    exact hf

end Commands

variable {P : Book X ℓ} {Y : Type} [DecidableEq Y] [Fintype Y]

open Real (exp)

omit [DecidableEq Y] in
lemma aff_small {R : Type} [SeminormedCommRing R] [NormOneClass R]
    {M : Matrix Y Y R} {a : ℝ} (d : ℕ) (ha : 0 ≤ a) (h : MatSmall a M) :
    MatSmall (d * (Fintype.card Y + a)) (affMat d M 0) := by
  intro i j
  refine (norm_affMat_le (Real.one_le_exp_iff.mpr ha) h (b := 0)
    (by intro i; rw [Pi.zero_apply, norm_zero]; positivity) i j).trans ?_
  rw [Real.exp_nat_mul,Real.exp_add]
  gcongr
  exact Real.add_one_le_exp _

def amp (v : View X Y) (d D : ℕ) (hD : d * (Fintype.card Y + 1) ≤ D) :
    Amp J (Mon Y d) D where
  rep := v.rep d
  map_rep := v.map_rep d
  degree i j := by
    refine (totalDegree_affMat_le (k := 1) ?_ (by simp) i j).trans
      ((Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans hD)
    intro u l
    rcases v.entries (vars J) u l with h|h|⟨_,_,h⟩ <;> rw [h] <;> simp [vars]
  small {R} _ _ {M a} ha h := by
    have hu : MatSmall a (v.promote M) := by
      intro i j
      rcases v.entries M i j with h'|h'|⟨_,_,h'⟩ <;> rw [h']
      · rw [norm_zero]; positivity
      · rw [norm_one]; exact Real.one_le_exp ha
      · exact h _ _
    intro i j
    refine (aff_small _ ha hu i j).trans (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ d * ((Fintype.card Y + 1 : ℝ) * (1+a)) := by
        gcongr
        nlinarith only [ha, Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact_mod_cast hD
  card := by
    calc
      _ ≤ (d + 1 : ℝ) ^ Fintype.card Y := by exact_mod_cast Mon.card_le Y d
      _ ≤ (exp d) ^ Fintype.card Y := by gcongr; exact Real.add_one_le_exp _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,mul_comm,Real.exp_le_exp]
        exact_mod_cast (Nat.mul_le_mul_left d (Nat.le_succ _)).trans hD

lemma gauge_twist (v : View X Y) (d : ℕ) {R : Type} [CommRing R]
    (f : ℂ_[p] →+* R) (B : Matrix J J ℂ_[p]) (m : Matrix J J R)
    (h : Commute (((X.tr⁻¹).val * B).map f) m) :
    Commute ((((v.gauge d)⁻¹).val * v.rep d B).map f) (v.rep d m) := by
  let n := X.tr.val.map f * m * (X.tr⁻¹).val.map f
  have bg : B.map f * m = n * B.map f := by
    rw [Matrix.map_mul] at h
    unfold n
    rw [mul_assoc,mul_assoc,← h.eq,← mul_assoc,← mul_assoc,← Matrix.map_mul,
      Units.mul_inv, Matrix.map_one _ (map_zero f) (map_one f), one_mul]
  have tx := v.gauge_intertwine d f (m := m) (m' := n) (by
    unfold n
    rw [mul_assoc _ ((X.tr⁻¹).val.map f), ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero f) (map_one f), mul_one])
  have tt : ((v.gauge d)⁻¹).val.map f * v.rep d n =
      v.rep d m * ((v.gauge d)⁻¹).val.map f := by
    have hh := congrArg
      (fun z => ((v.gauge d)⁻¹).val.map f * z * ((v.gauge d)⁻¹).val.map f) tx.symm
    beta_reduce at hh
    rwa [mul_assoc,mul_assoc,← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero f) (map_one f),mul_one,
      ← mul_assoc _ _ (v.rep d m), ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero f) (map_one f),
      one_mul] at hh
  unfold Commute SemiconjBy
  rw [Matrix.map_mul,v.map_rep,mul_assoc,← map_mul,bg,map_mul,← mul_assoc,tt,mul_assoc]

abbrev levels (a B e : ℕ) (h : a+1+1000 ≤ B) (he : 0 < e) : Levels :=
  ⟨a+1,B,e,h,he⟩

/-- Stage with all eventual estimates in force (apart from the wires themselves). -/
structure Stage (C : Commands P) (S : Scale ℓ) (v : View X Y) (a ε : ℝ) where
  D : Deck P.G
  lab : P.Labelling D S.level
  e : ℕ
  pos : 0 < e
  size : D.A.deg ≤ S.s ^ e
  big : S.a+1+1000 ≤ S.B
  hs : 2 ≤ S.s
  width : exponent (Fintype.card J) P.C ≤ S.L
  degree : S.deg * (Fintype.card Y + 1) ≤ S.s^(S.a+1)
  box : ∀ j, S.Box 0 C.cap (C.g j)
  excite : Excites X S (ι := J) 1 0 0 C.cap C.g
  growth (γ) (n : ℕ) : (n : ℝ) ≤ (S.s : ℝ)^401 →
    Short S.s n γ → Upper P.b P.C S.s (P.right γ)
  small : MatSmall (a * (S.s:ℝ)^(S.B-1)) (v.gauge S.deg).val ∧
    MatSmall (a * (S.s:ℝ)^(S.B-1)) ((v.gauge S.deg)⁻¹).val
  slack' : ∀ R : Race P.G J (levels _ _ e big pos) S.s, R.Slack a
  tenth : a ≤ 1/10
  margin : 20*a + ((S.s ^ P.C : ℕ) : ℝ)⁻¹ ≤ ε

namespace Stage

variable {C : Commands P} {S : Scale ℓ} {v : View X Y} {a ε : ℝ}
  (t : Stage C S v a ε)

abbrev L := levels _ _ t.e t.big t.pos

abbrev R : Race P.G J t.L S.s :=
  { t.D with
    Y := Mon Y S.deg
    amp := amp v _ _ t.degree
    size := t.size }

lemma slack : t.R.Slack a := t.slack' _

lemma gauge (σ) :
    t.R.Gauge P.T P.x P.y σ a (v.gauge S.deg).val ((v.gauge S.deg)⁻¹).val where
  inv := Units.inv_mul _
  back := by rw [Race.diskAction,Race.diskAction,← map_mul,P.back,map_one]
  central z :=
    ⟨gauge_twist v _ _ _ _ (P.twist σ z).1, gauge_twist v _ _ _ _ (P.twist σ z).2⟩
  small := t.small.1
  small' := t.small.2

abbrev H := t.D.Sheet P.x × Fin (t.L.jets S.s)

lemma nonempty : Nonempty t.H :=
  haveI : Nonempty (t.D.Sheet P.x) := Fintype.card_pos_iff.mp
    ((t.R.card_sheet P.x).symm ▸ t.D.deg_pos)
  haveI : Nonempty (Fin (t.L.jets S.s)) := Fin.pos_iff_nonempty.mp S.M_pos
  inferInstanceAs (Nonempty (_ × _))

def panel : Panel J S t.H C.cmd where
  g := C.g
  frame i := t.lab.frame i.1
  move j := .prodCongr (t.D.turn P.G.arch (C.path j)) (.refl _)

lemma turn_symm (γ : πpath (P.G.z P.x) (P.G.z P.x)) :
    t.D.turn P.G.arch γ.symm = (t.D.turn P.G.arch γ)⁻¹ := by
  let g := t.D.turn P.G.arch (x := P.x)
  have trans (u v) : g (u.trans v) = g v * g u := t.R.complexEquiv_trans P.G.arch _ _
  change g γ.symm = (g γ)⁻¹
  rw [eq_inv_iff_mul_eq_one,← trans]
  apply mul_right_cancel (b := g γ)
  rw [one_mul, ← trans, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

lemma valid : t.panel.Valid 0 C.cap (t.e + S.B) where
  card := by
    rw [Fintype.card_prod,Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul ((t.R.card_sheet _).le.trans t.size) le_rfl
  num := by unfold Commands.cap; omega
  box := t.box
  inverse i := by
    obtain ⟨j,hj⟩ := C.inverse i
    refine ⟨j, ?_⟩
    simp only [panel,Commands.g,Function.comp_apply,hj,P.inverse,t.turn_symm,true_and]
    rfl
  compat i h := t.lab.left _ _

def index : S.State t.H Y ≃ t.R.State P.x := swap.symm

def target (δ : GK K) (hδ : (δ : GQ) ∈ GK P.F) : S.State t.H Y ≃ t.R.State P.y :=
  t.index.trans (t.R.move (P.disk δ hδ) P.x P.y)

lemma count : (Fintype.card (S.State t.H Y) : ℝ) = t.R.count := by
  rw [Fintype.card_congr t.index, t.R.card_state]

lemma copies {R : Type} [CommRing R] (g : GL (Mon Y S.deg) R) :
    (glCopies t.H g).val = (acts _ _ g.val).submatrix t.index t.index := by
  rw [acts_swap]
  rfl

lemma ideal (i : C.cmd) :
    t.panel.ideal v i =
      (t.R.archTensor P.T P.G.arch (C.path i) ⊗ₖ 1).submatrix
        t.index t.index := by
  ext ⟨⟨j,b⟩,n⟩ ⟨⟨k,c⟩,m⟩
  rw [Panel.ideal, of_apply, submatrix_apply, kroneckerMap_apply,
    Race.archTensor, kroneckerMap_apply, P.iso]
  let u := t.D.turn P.G.arch (C.path i)
  let r := v.rep S.deg (dress X.left.P (C.g i)).val n m
  change (if ((j,b) : t.H) = (u k,c) then r else 0) =
    permMat ℂ u j k * r * (1 : Matrix (Fin (t.L.jets S.s)) _ ℂ) b c
  rw [permMat_apply,Matrix.one_apply]
  simp [eq_comm (a := j),ite_and]
  split_ifs <;> rfl

lemma window (δ σ : GK K) (hδ : (δ : GQ) ∈ GK P.F) (hσ : (σ : GQ) ∈ GK P.F)
    {B : Matrix (t.R.State P.y) (t.R.State P.y) ℂ}
    (hB : B ∈ Continuation.allowed _ _
      (t.R.carriers P.T (P.arch δ σ hδ hσ) P.y P.y (5*a))) :
    Window v (last t.panel (X.passMod ℓ S.level δ σ)) P.b P.C
      (B.submatrix (t.target δ hδ) (t.target δ hδ)) := by
  rintro ⟨j,b⟩ ⟨k,c⟩
  induction hB using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => exact Submodule.add_mem _ ih ik
  | smul _ _ _ ih => exact Submodule.smul_mem _ _ ih
  | mem B hb =>
    obtain ⟨_,⟨γ,n,hn,path,rfl⟩,N,rfl⟩ := hb
    let e := t.D.join (P.disk δ hδ) P.x P.y
    let u := t.D.turn (P.arch δ σ hδ hσ) γ
    rw [Race.archTensor,P.iso']
    let r := v.rep S.deg (dress X.right.P (P.right γ)).val
    change of (fun i l => permMat ℂ u (e j) (e k) * r i l * N b c) ∈ _
    rw [permMat_apply]
    split
    · rename_i h
      rw [show of (fun i l => 1 * r i l * N b c) = N b c • r by ext; simp [mul_comm]]
      apply Submodule.smul_mem
      have growth := t.growth γ n
        (hn.trans (mul_le_of_le_one_left (by positivity) (by linarith only [t.tenth]))) path
      exact Submodule.subset_span
        ⟨_,growth, t.lab.right δ σ hδ hσ k j γ h,rfl⟩
    · simp only [zero_mul]
      exact Submodule.zero_mem _

include t in
lemma twenty : 20*a ≤ ε :=
  (le_add_of_nonneg_right (by positivity)).trans t.margin

def gate (A : C.cmd → t.R.Mat P.x P.x) : Gates S t.H Y C.cmd :=
  fun i => (A i).submatrix t.index t.index

def sent (δ : GK K) (hδ : (δ : GQ) ∈ GK P.F) (B : C.cmd → t.R.Mat P.y P.y) :
    Gates S t.H Y C.cmd :=
  fun i => ((B i).submatrix (t.target δ hδ) (t.target δ hδ)).map (δ : GQ)

lemma terminal {B : C.cmd → t.R.Mat P.y P.y}
    (hB : ∀ i, t.R.OK P.T 4 (5*a) (B i))
    (δ σ : GK K) (hδ : (δ : GQ) ∈ GK P.F) (hσ : (σ : GQ) ∈ GK P.F) :
    TerminalOK v t.panel 0 C.cap ε δ σ (t.sent δ hδ B) := by
  refine terminal_of_window _ _ P.b _ _ t.width (by unfold Commands.cap; omega)
    t.hs t.margin _ _ _ (fun i => ?_)
  obtain ⟨_,hb,lk⟩ := (hB i).loc (P.arch δ σ hδ hσ)
  rw [t.count]
  refine ⟨_,t.window _ _ hδ hσ hb, ?_⟩
  exact ((lk.near (by linarith only [t.tenth]) (t.L.u_le_loc _ S.s_pos)).submatrix
    (t.target δ hδ) (t.target δ hδ)).mono
      (mul_le_mul_of_nonneg_right (by linarith only [t.slack.1]) t.R.count_nonneg)
      le_rfl

variable {A : C.cmd → t.R.Mat P.x P.x}

lemma reference (h : ∀ i, t.R.Good P.T 0 a (C.path i) (A i)) :
    RefOK v t.panel ε (t.gate A) where
  height i :=
    ((h i).height.submatrix t.index t.index).affineHeight_le.trans
      (mul_le_of_le_one_left (t.L.cost_nonneg ..) (by linarith only [t.tenth]))
  near i := by
    rw [t.ideal,t.count]
    exact (((h i).ref.near (by linarith only [t.tenth]) le_rfl).submatrix t.index t.index).mono
      (mul_le_mul_of_nonneg_right (by linarith only [t.twenty,t.slack.1]) t.R.count_nonneg)
      le_rfl

lemma works {γ : πpath (P.G.z P.x) (P.G.z P.y)}
    {U : t.R.Mat P.x P.y} {V : t.R.Mat P.y P.x}
    (h : ∀ i, t.R.Good P.T 0 a (C.path i) (A i))
    (hu : t.R.Good P.T 4 a γ U) (hv : t.R.Good P.T 4 a γ.symm V) :
    Works (ι := J) P.G.ρ S 1 0 0 C.cap (t.e + S.B) v ε P.F := by
  refine ⟨t.H,C.cmd,inferInstance,inferInstance,t.nonempty,inferInstance,
    t.panel,t.valid,t.excite,_,t.reference h,?_⟩
  intro δ hδ
  let B i := U*A i*V
  have hb i : t.R.OK P.T 4 (5*a) (B i) :=
    Race.ok_bridge S.s_pos t.slack hu hv (h i)
  refine ⟨_,⟨fun i => ?_,fun i => ?_⟩,fun σ => t.terminal hb δ σ hδ⟩
  · apply le_trans (Arith.affineHeight_map (δ : GQ) _).le
    apply ((hb i).height.submatrix (t.target δ hδ) (t.target δ hδ)).affineHeight_le.trans
    refine (mul_le_of_le_one_left (t.L.cost_nonneg ..)
      (by linarith only [t.tenth])).trans ?_
    exact pow_le_pow_right₀ (by exact_mod_cast (S.s_pos : 1 ≤ _))
      (by change S.B+9 ≤ _; omega)
  · have eqn : (t.sent δ hδ B i).map P.G.ρ =
        (((B i).map (leftEmb P.G.ρ δ)).submatrix
          (t.R.move (P.disk δ hδ) P.x P.y) (t.R.move (P.disk δ hδ) P.x P.y)).submatrix
            t.index t.index := rfl
    rw [t.count,t.copies,t.copies,eqn,submatrix_mul_equiv,submatrix_mul_equiv]
    have ln := Race.linked_bridge t.slack hu hv (h i) (P.disk δ hδ) (t.gauge _)
    exact ((ln.near (by linarith only [t.tenth]) (t.L.u_le_acc _ _ S.s_pos)).symm.submatrix
      t.index t.index).mono
        (mul_le_mul_of_nonneg_right (by linarith only [t.twenty]) t.R.count_nonneg) le_rfl

end Stage

open scoped PowerGrade

omit [DecidableEq Y] in
lemma afford (g : Matrix Y Y ℂ_[p]) {d B : ℕ} (h : d+1+1000 ≤ B)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s : ℕ in atTop,
      MatSmall (a*(s:ℝ)^(B-1)) (affMat (s^d) g 0) := by
  have : ∀ᶠ s : ℕ in atTop,
      ((s^d : ℕ) : ℝ) * (Fintype.card Y + (s:ℝ)) ≤ a*(s:ℝ)^(B-1) := by
    push_cast
    cases isEmpty_or_nonempty Y
    · simp only [Fintype.card_eq_zero,Nat.cast_zero,zero_add]
      power_grade
    · power_grade
  have gsmall : ∀ᶠ s : ℕ in atTop, MatSmall s g := by
    simp only [MatSmall,eventually_all]
    intro i j
    exact (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [this,gsmall] with s h hs
  exact (aff_small _ (by positivity) hs).mono h

lemma gauge_eventually (v : View X Y) {d B : ℕ} (h : d+1+1000 ≤ B)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s : ℕ in atTop,
      MatSmall (a*(s:ℝ)^(B-1)) (v.gauge (s^d)).val ∧
      MatSmall (a*(s:ℝ)^(B-1)) ((v.gauge (s^d))⁻¹).val := by
  simp only [View.gauge_val,View.gauge_inv_val,eventually_and]
  exact ⟨afford _ h ha,afford _ h ha⟩

public theorem BookRule.assemblyStep (wire : Wiring) : BookRule := by
  intro K p _ J _ _ X ℓ P ready
  obtain ⟨e₀,ready⟩ := ready
  obtain ⟨C⟩ := exists_commands P
  refine ⟨C.cap,.of_forall fun d => ?_⟩
  filter_upwards [eventually_ge_atTop (d+1+1000)] with B big
  filter_upwards [eventually_ge_atTop (exponent (Fintype.card J) P.C)] with L width
  let e := L * e₀ + 1
  let lev := levels _ _ e big (Nat.zero_lt_succ _)
  refine ⟨e+B,fun Y _ _ v ε hε => ⟨P.F,P.finite,?_⟩⟩
  let S (k) : Scale ℓ := ⟨d,B,L,k⟩
  have ht : Tendsto (fun k => (S k).s) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ℓ.property.one_lt
  let a := min (1/10) (ε/40)
  have ha : 0 < a := by unfold a; positivity
  have tenth : a ≤ 1/10 := min_le_left ..
  have ha' : a ≤ 1 := by linarith only [tenth]
  have margin : ∀ᶠ s in atTop, 20*a + ((s^P.C : ℕ) : ℝ)⁻¹ ≤ ε := by
    simp only [← le_sub_iff_add_le', Nat.cast_pow, ← one_div]
    have : 0 < ε - 20*a := by linarith only [hε,show a ≤ ε/40 from min_le_right ..]
    have := P.pos
    power_grade
  have pos : 0 < lev.a := Nat.zero_lt_succ _
  let γ : πpath (P.G.z P.x) (P.G.z P.y) :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  filter_upwards [C.data S ht, ht.eventually (gauge_eventually v big ha),
    ht.eventually margin, ht.eventually P.growth,
    ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (Fintype.card Y + 1)),
    ht.eventually (eventually_slack P.G J lev ha),
    ht.eventually (wire P.T pos γ 4 le_rfl a ha ha'),
    ht.eventually (wire P.T pos γ.symm 4 le_rfl a ha ha'),
    ht.eventually (eventually_all.mpr fun i =>
      wire P.T pos (C.path i) 0 (by decide) a ha ha')]
      with k data small hm growth hs degree slack forward backward main
  obtain ⟨D,hD,⟨lab⟩⟩ := ready (S k).level
  have size : D.A.deg ≤ (S k).s ^ e := by
    refine hD.trans ?_
    change (S k).N ^ e₀ ≤ _
    rw [(S k).N_eq, ← pow_mul]
    exact Nat.pow_le_pow_right (S k).s_pos (Nat.le_succ _)
  have deg : (S k).deg * (Fintype.card Y + 1) ≤ (S k).s ^ (d+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ degree
  let t : Stage C (S k) v a ε :=
    ⟨D,lab,e,lev.epos,size,big,hs,width,deg,data.1,data.2,growth,small,slack,tenth,hm⟩
  choose A hA using fun i => main i t.R
  obtain ⟨_,hu⟩ := forward t.R
  obtain ⟨_,hv⟩ := backward t.R
  exact t.works hA hu hv

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
