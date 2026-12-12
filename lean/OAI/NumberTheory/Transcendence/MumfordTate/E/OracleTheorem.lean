module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredOracleDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.OrbitTheorem
public import OAI.NumberTheory.Transcendence.Eff.Finsets
public import OAI.NumberTheory.Transcendence.Eff.Tensor
public import OAI.NumberTheory.Transcendence.Eff.ZMod

/-!
# The effective orbit algorithms

* `OracleToolkit.assemblyStep`: all algorithms of OracleDefs.
* `MeasuredOracle.assemblyStep`: candidate generation from the cloud
  threshold (`L.Arch.Claim`). As this threshold takes two global absolute
  natural constants, we also give `can_density` which takes them as inputs.
  A convenient version of the tree search is to semidecide closure of a
  finite list containing the root; the existence argument limits depth,
  but the search itself needn't know the depth bound.

The underlying existence and correctness results (incl. all formulae
computed here) are in OrbitTransport, OrbitTheorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence
open Effective Matrix

/-! ## Summand computations -/

namespace Summand
universe u v

@[effect] theorem can_B :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n], getE (@B n _ _)) := by
  eff_intro' n (w,h)
  eff_apply h eff_fst

@[effect] theorem can_s :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n], getE (@s n _ _)) := by
  eff_intro' n (w,h)
  eff_apply h eff_snd

@[effect] theorem can_mk :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n], getE (@Summand.mk n _ _)) := by
  eff_intro' n b s
  eff_rep
  eff

@[effect] theorem can_eq :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ decEqE (Summand n)) := by
  eff_intro' n x y
  rw [Summand.ext_iff]
  eff

@[effect] theorem can_enumerate :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ enumerate (Summand n)) := by
  eff_intro' n
  eff_enum fun p : GL n ℤ × Finset n => ⟨p.1,p.2⟩
  · exact fun w => ⟨(w.B,w.s),rfl⟩
  · eff
  · eff

@[effect] theorem can_incl :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ getE (@incl n _ _)) := by
  eff_expand incl
  eff

@[effect] theorem can_coord :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ getE (@coord n _ _)) := by
  eff_expand coord
  eff

@[effect] theorem can_proj :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ getE (@proj n _ _)) := by
  eff_expand proj
  eff

@[effect] theorem can_rest :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ getE (@rest n _ _)) := by
  eff_expand rest
  eff

@[effect] theorem can_dual :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ getE (@dual n _ _)) := by
  eff_expand dual
  eff

@[effect] theorem can_empty :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ getE (@empty n _ _)) := by
  eff_expand empty
  eff

@[effect] theorem can_full :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ getE (@full n _ _)) := by
  eff_expand full
  eff

@[effect] theorem can_over :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (R : Type v) [CommRing R] [ERep R],
      finData n ⟶ₑ decEqE R ⟶ₑ ringOps R ⟶ₑ
      INPUT (w : Summand n) (x : n → R), getE (x ∈ w.over R)) := by
  eff_intro' n R w x
  rw [mem_over_proj]
  eff

/-- Decide a saturation certificate. -/
@[effect] theorem can_fullSpan :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (m : Type v) [DecidableEq m] [Fintype m] [ERep m],
      finData n ⟶ₑ finData m ⟶ₑ
      INPUT (A : Matrix n m ℤ) (w : Summand n), INPUT d H, getE (FullSpan A w d H)) := by
  eff_intro' n m A w d H
  eff_via 0 < d ∧ w.proj * A = A ∧ A * H = d • w.proj
  · eff
  · exact propext ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

/-- Saturate. -/
theorem can_saturate :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (m : Type v) [DecidableEq m] [Fintype m] [ERep m],
      finData n ⟶ₑ finData m ⟶ₑ
      INPUT A : Matrix n m ℤ,
      FIND s : Summand n × ℕ × Matrix m n ℤ, FullSpan A s.1 s.2.1 s.2.2) := by
  eff_intro' n m A
  eff_search
  · obtain ⟨w,d,H,h⟩ := exists_fullSpan A
    exact ⟨(w,d,H), h⟩
  · eff
  · eff

end Summand

namespace MumfordTate.E
universe u v w

/-! ## Finite image algorithms -/

theorem can_ofMatrices :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (G : Type w) [Group G] (ρ : G →* GL n ZHat),
      finData n ⟶ₑ rhoMatrices ρ ⟶ₑ rhoData ρ) := by
  classical
  eff_intro' n G ρ +_ +rm k
  eff_obtain l hl := rm k
  · eff
  eff_obtain m hm : listAll (GL n (ZMod k))
  · eff
  eff_use m.filter (fun A => A.val ∈ l)
  · eff
  · intro A
    simp only [List.mem_filter, hm, true_and, decide_eq_true_eq, hl, Units.ext_iff]
    rfl

theorem can_clears :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (m : Type v) [DecidableEq m] [Fintype m] [ERep m],
      finData n ⟶ₑ finData m ⟶ₑ
      INPUT A : Matrix n m ℚ,
      FIND z : ℕ × Matrix n m ℤ, Clears A z.1 z.2) := by
  eff_intro' n m A
  eff_search
  · obtain ⟨a,B,h⟩ := exists_clears A
    exact ⟨(a,B),h⟩
  · eff
  · eff_expand Clears
    eff

theorem can_extract :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (m : Type v) [DecidableEq m] [Fintype m] [ERep m]
      (G : Type w) [Group G] (ρ : G →* GL n ZHat) (τ : G →* GL m ZHat),
      finData n ⟶ₑ finData m ⟶ₑ
      INPUT (A : Matrix n m ℚ) (B : Matrix m n ℚ),
      ALL (_ : Extract ρ τ A B), rhoData τ ⟶ₑ rhoData ρ) := by
  eff_intro' n m G ρ τ A B h +rt
  eff_obtain a ha := can_clears n m A
  · eff
  · eff
  · eff
  eff_obtain b hb := can_clears m n B
  · eff
  · eff
  · eff
  eff_apply can_ofMatrices
  · eff
  eff_intro' k
  let : NeZero (a.1*b.1*k) :=
    ⟨(mul_pos (mul_pos ha.pos hb.pos) (NeZero.pos k)).ne'⟩
  eff_obtain l hl := rt (a.1*b.1*k)
  · eff
  eff_use l.map fun M => readLevel a.2 b.2 (a.1*b.1) k M.val
  · eff_expand readLevel
    eff
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨M,hM,rfl⟩
      obtain ⟨g,rfl⟩ := (hl M).mp hM
      exact ⟨g, (h.readLevel ha hb k g).symm⟩
    · rintro ⟨g,rfl⟩
      exact ⟨_, (hl _).mpr ⟨g,rfl⟩, h.readLevel ha hb k g⟩

@[effect] theorem can_mem_orbitAt :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (G : Type w) [Group G] (ρ : G →* GL n ZHat),
      finData n ⟶ₑ rhoData ρ ⟶ₑ
      INPUT (e : n → ℤ) (k : ℕ),
      ALL [NeZero k], INPUT x, getE (x ∈ orbitAt ρ e (ZHat.mod k))) := by
  eff_intro' n G ρ +_ +rd e k x
  eff_obtain l hl := rd k
  · eff
  rw [orbitAt_mem_iff_sum k l hl]
  eff

theorem can_congruences :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (G : Type w) [Group G] (ρ : G →* GL n ZHat),
      finData n ⟶ₑ rhoData ρ ⟶ₑ OrbitCongruences ρ) := by
  classical
  eff_intro' n G ρ e W d h
  eff_obtain l hl : listAll (n → ZMod d)
  · eff
  eff_use l.filter (fun x => x ∈ orbitAt ρ e (ZHat.mod d))
  · eff
  · intro x
    rw [List.mem_filter, and_iff_right (hl _), decide_eq_true_eq]
    exact h.mem_iff x

/-! ## Refinement -/

@[local effect] theorem can_sep :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT l : List (Summand n × ℕ),
      getE (Separates · l) ∧ₑ getE (IsMultiplier l)) := by
  eff_expand Separates IsMultiplier
  eff

theorem can_exactOf :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (G : Type w) [Group G] (ρ : G →* GL n ZHat),
      finData n ⟶ₑ rhoData ρ ⟶ₑ OrbitOracle ρ ⟶ₑ OrbitExact ρ) := by
  eff_intro' n G ρ +_ +_ +oo e
  eff_obtain l hl := oo e
  · eff
  eff_obtain k hk : FIND k, 0 < k ∧ Separates k l
  · eff_search
    · exact exists_separates l
    · eff
    · eff
  let : NeZero k := ⟨hk.1.ne'⟩
  have good := hk.2.correct hl
  eff_obtain r hr : FIND r, r ∈ l ∧ orbitAt ρ e (ZHat.mod k) = r.1.over (ZMod k)
  · eff_search
    · exact good.1
    · eff
    · eff_intro r
      rw [SetLike.ext_iff]
      eff
  eff_obtain c hc : FIND c, IsMultiplier l c
  · eff_search
    · exact exists_multiplier l
    · eff
    · eff
  eff_use (r.1,c)
  · eff
  · exact good.2 r hr.1 hr.2 c hc

/-! ## Sandwich -/

theorem can_sandwich :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (m : Type v) [DecidableEq m] [Fintype m] [ERep m]
      (G : Type w) [Group G] (ρ : G →* GL n ZHat) (τ : G →* GL m ZHat),
      finData n ⟶ₑ finData m ⟶ₑ
      INPUT (A : Matrix n m ℚ) (B : Matrix m n ℚ),
      ALL (_ : Sandwich ρ τ A B), OrbitOracle τ ⟶ₑ OrbitOracle ρ) := by
  eff_intro' n m G ρ τ A B h +ot e
  eff_obtain a ha := can_clears n m A
  · eff
  · eff
  · eff
  eff_obtain b hb := can_clears m n B
  · eff
  · eff
  · eff
  eff_obtain l hl := ot (b.2 *ᵥ e)
  · eff
  eff_obtain ls hls := can_list_choose (Summand m × ℕ) (Summand n × ℕ)
    (fun r s => OrbitCert τ (b.2 *ᵥ e) r.1 r.2 → OrbitCert ρ e s.1 s.2) l
  · eff
  · eff_intro r _
    eff_obtain z hz := Summand.can_saturate n m (a.2 * r.1.proj)
    · eff
    · eff
    · eff
    eff_use (z.1,r.2*z.2.1)
    · eff
    · exact fun hr => h.orbitCert ha hb hr hz
  eff_use ls
  · eff
  · obtain ⟨r,hr,ho⟩ := hl
    obtain ⟨s,hs,hi⟩ := (match_of_forall₂ hls).1 r hr
    exact ⟨s,hs,hi ho⟩

theorem OracleToolkit.assemblyStep : OracleToolkit where
  ofMatrices := can_ofMatrices
  exactOf := can_exactOf
  congruences := can_congruences
  extract := can_extract
  sandwich := can_sandwich

/-! ## Computing candidate lists from density -/

open Density Duality _root_.OAI.NumberTheory.Transcendence.MumfordTate.E.Tree

@[effect] theorem can_cost :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ getE (@Summand.cost n _ _)) := by
  eff_expand Summand.cost mvMass
  eff

@[effect] theorem can_threshold :
    Can (ALL (T : Type) [DecidableEq T] [Fintype T] [ERep T],
      finData T ⟶ₑ getE (@threshold T _ _)) := by
  eff_expand threshold localThreshold tower invRadius returnCost
  eff

@[local effect] theorem eff_large : Eff Large := by
  eff_expand Large
  eff

@[local effect] theorem can_root :
    Can (ALL (T : Type) [DecidableEq T] [Fintype T] [ERep T], finData T ⟶ₑ getE (root T)) := by
  eff_expand Tree.root
  eff

@[local effect] theorem can_test :
    Can (ALL (T : Type) [DecidableEq T] [Fintype T] [ERep T],
      finData T ⟶ₑ
      INPUT (e : T → ℤ) (n : ℕ) (k : Unit ⊕ Box T n), getE (Tree.test e k)) := by
  eff_expand Tree.test vec freq
  eff

@[local effect] theorem can_child :
    Can (ALL (T : Type) [DecidableEq T] [Fintype T] [ERep T],
      finData T ⟶ₑ
      INPUT (p : Node T) (v : T → ℤ) (q : Node T), semi (Child p v q)) := by
  eff_expand Child Tree.extend
  eff

@[local effect] theorem can_branches :
    Can (ALL (T : Type) [DecidableEq T] [Fintype T] [ERep T],
      finData T ⟶ₑ
      INPUT (D : Summand T → ℕ) (e : T → ℤ) (l : List (Node T)), semi (Branches D e l)) := by
  eff_expand Branches
  eff

theorem can_density :
    Can (ALL (T : Type) [DecidableEq T] [Fintype T] [ERep T]
      (ρ : GQ →* GL T ZHat) (H : Subgroup GQ),
      finData T ⟶ₑ
      INPUT a t B D, ALL (_ : Config ρ H a t B D),
      OrbitOracle (rep ρ H)) := by
  eff_intro' T ρ H a t B D cfg e
  eff_obtain l hl : FIND l, root T ∈ l ∧ Branches (threshold a t B D) e l
  · eff_search
    · exact exists_branches (threshold_pos a t B D) e (root T)
    · eff
    · eff
  eff_use l
  · eff
  · exact certify cfg hl.1 hl.2

theorem MeasuredOracle.assemblyStep (h : L.Arch.Claim) : MeasuredOracle := by
  obtain ⟨a,t,hcfg⟩ := uniform_config h
  constructor
  eff_intro' T F C ρ hc hl H ho B D hb hd
  eff_apply can_density T ρ H a t B D (hcfg hc hl ho hb hd) <;> eff

end MumfordTate.E
end OAI.NumberTheory.Transcendence
