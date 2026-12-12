module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.FlagData
public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath

/-!
# Transferring markings

We carry density over to flag-stability and the Galois factorization.
We then combine all the packet ingredients. To mark *any* algebraic
cover with equivariant labels, it's enough to have an expansion for
one cover with reading (a `Lamp`). We transfer using an invariant
relation, hence idempotent, on the product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MeasureET

open Curves MumfordTate.L MumfordTate.M Matrix Filter
open scoped LaurentSeries

namespace ArithKit

variable [EtaleAnFacts]
variable {B : Base} {J : Type} [Fintype J] [DecidableEq J]

structure Lamp (rhoC : Γ B →* GL J ZHat) (η : J → ℤ) (m : ℕ) [NeZero m] where
  M : Cover B.line
  put : Sol (point B).rv M → J → ZMod m
  action (g : Γ B) (t) : put (g.trSol t) =
    (GeneralLinearGroup.map (ZHat.mod m) (rhoC g)).val *ᵥ put t
  expand : M →ₐ[B.line.R] ℚ⸨X⸩
  denom (a) : LaurentSeries.HasDenom (expand a)
  seed : Sol (point B).rv M
  put_seed : put seed = fun j => (η j : ZMod m)
  sums (a) : ∃ δ : ℝ, 0 < δ ∧ ∀ x : B.plane, ‖(x:ℂ)‖ < δ →
    ∀ p : Path B.anchor x, B.InCusp p →
      HasSum (fun l : ℤ => ((expand a).coeff l : ℂ) * (x:ℂ) ^ l)
        ((walk B (.mk p)).trSol seed a : ℂ)

variable {rhoC : Γ B →* GL J ZHat} {η : J → ℤ} {m : ℕ} [NeZero m]

structure Lamp.Agrees (W : Lamp rhoC η m) {y : TracePt B.line}
    (ev : ℚ⸨X⸩ → y.Ω) (decays : ℚ⸨X⸩ → Prop)
    (read : Arrow B y → J → ZMod m) : Prop where
  good (a) : decays (W.expand a)
  spec (g : Arrow B y) : ∃ t, W.put t = read g ∧ ∀ a, ev (W.expand a) = g.trSol t a

open TensorProduct

/-- Recording an invariant relation on each sheet by a zero-one function. -/
theorem Lamp.record (W : Lamp rhoC η m)
    {I : Type} {act : Γ B →* Equiv.Perm I} {A : Cover B.line} (D : Model B act A)
    (P : I → (J → ZMod m) → Prop) [DecidableRel P]
    (h : ∀ (g : Γ B) i v,
      P (act g i) ((GeneralLinearGroup.map (ZHat.mod m) (rhoC g)).val *ᵥ v) ↔ P i v) :
    ∃ c : Fin A.deg → W.M,
      IsIdempotentElem (∑ j, W.expand (c j) ⊗ₜ[B.line.R] A.basis j) ∧
      ∀ y (g : Arrow B y) i t,
        ∑ j, g.trSol t (c j) * (D.atPath g i).val (A.basis j) =
          if P i (W.put t) then 1 else 0 := by
  obtain ⟨c, hc, e⟩ := EtSite.transfer_idem A.basis
    (fun s t => P (D.equiv.symm s) (W.put t))
    (fun g s t => by
      obtain ⟨i,rfl⟩ := D.equiv.surjective s
      rw [D.action, Equiv.symm_apply_apply, W.action, h, Equiv.symm_apply_apply])
  refine ⟨c, ?_, fun y g i t => ?_⟩
  · simpa using hc.map (Algebra.TensorProduct.map W.expand (AlgHom.id _ _))
  · simp only [Model.atPath_apply]
    rw [e]
    simp

omit [EtaleAnFacts] in
theorem cusp_coord {A : Cover B.line} (c : Fin A.deg → ℚ⸨X⸩) (j) :
    (∑ i, c i ⊗ₜ A.basis i : A.Cusp).coord A.basis j = c j := by
  have : ∀ i, c i ⊗ₜ[B.line.R] A.basis i =
      c i • A.basis.baseChange ℚ⸨X⸩ i := by simp [TensorProduct.smul_tmul']
  simp [this, Cover.Cusp.coord]

theorem Lamp.record' (W : Lamp rhoC η m)
    {I : Type} {act : Γ B →* Equiv.Perm I} {A : Cover B.line} (D : Model B act A)
    (P : I → (J → ZMod m) → Prop) [DecidableRel P]
    (h : ∀ (g : Γ B) i v,
      P (act g i) ((GeneralLinearGroup.map (ZHat.mod m) (rhoC g)).val *ᵥ v) ↔ P i v) :
    ∃ d : A.Cusp, IsIdempotentElem d ∧
      (∀ j, LaurentSeries.HasDenom (d.coord A.basis j)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x : B.plane, ‖(x:ℂ)‖ < δ →
        ∀ p : Path B.anchor x, B.InCusp p →
        ∀ i t, B.Along A p (D.sheet i) t →
        HasValue B d t (if P i (fun j => (η j : ZMod m)) then 1 else 0)) ∧
      ∀ {y : TracePt B.line} {ev : ℚ⸨X⸩ → y.Ω} {decays} {read}, W.Agrees ev decays read →
        (∀ j, decays (d.coord A.basis j)) ∧
        ∀ g i, ∑ j, ev (d.coord A.basis j) * (D.atPath g i).val (A.basis j) =
          if P i (read g) then 1 else 0 := by
  obtain ⟨c, hc, e⟩ := W.record D P h
  refine ⟨_, hc, fun j => by rw [cusp_coord]; exact W.denom _, ?_, ?_⟩
  · choose δ pos test using fun j => W.sums (c j)
    obtain ⟨r, hr, le⟩ : ∃ r, 0 < r ∧ ∀ j, r ≤ δ j := by
      have : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j, r ≤ δ j :=
        eventually_all.mpr fun j => eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (pos j))
      exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and this).exists
    refine ⟨r, hr, fun x hx p hp i t ht =>
      ⟨fun j => (walk B (.mk p)).trSol W.seed (c j), fun j => ?_, ?_⟩⟩
    · rw [cusp_coord]
      exact test j x (hx.trans_le (le j)) p hp
    · rw [← D.along p i t ht, e, W.put_seed]
  · intro y ev decays read agree
    simp_rw [cusp_coord]
    refine ⟨fun _ => agree.good _, fun g i => ?_⟩
    obtain ⟨t,ht,eq⟩ := agree.spec g
    simp_rw [eq, e, ht]

end ArithKit

open ArithKit
variable {B : Base} {U F T : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T]

omit [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T] in
theorem flag_closed (R : Type*) [Zero R] [TopologicalSpace R] [T2Space R] :
    IsClosed {a : Matrix (U ⊕ F ⊕ T) _ R | IsFlag a} := by
  have h : Continuous (fun a : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R => a) := continuous_id
  have hu : Continuous (fun a : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R => a.toBlocks₂₁) :=
    continuous_matrix fun i j => h.matrix_elem (.inr i) (.inl j)
  have ht : Continuous (fun a : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R =>
     a.toBlocks₂₂.toBlocks₁₂) :=
    continuous_matrix fun i j => h.matrix_elem (.inr (.inl i)) (.inr (.inr j))
  convert ((isClosed_eq hu (continuous_const (y := 0))).inter
    (isClosed_eq ht (continuous_const (y := 0)))) using 1
  ext a
  exact ⟨fun h => ⟨h.u, h.t⟩, fun h => ⟨h.1,h.2⟩⟩

namespace ArithKit

variable {P : Probe B U F T} {rhoC : Γ B →* GL (U ⊕ F ⊕ T) ZHat}

theorem tblock_mon (valid : P.Valid) (p : B.Loop) : tblock (P.mon p).val = 1 := by
  apply Matrix.map_injective (f := algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ..)
  beta_reduce
  rw [Matrix.map_one _ (map_zero (algebraMap ℤ ℚ)) (map_one _)]
  exact (valid.good p).t_eq

def flagData [EtaleAnFacts] [Cover.Clopen] (valid : P.Valid) (hc : Continuous rhoC)
    (ha : ∀ p, rhoC (arch B p) = GeneralLinearGroup.map (algebraMap ℤ _) (P.mon p))
    (hg : ∀ σ, IsFlag (rhoC (sectionGal B σ)).val) : FlagData P (kit B) rhoC where
  continuous_rhoC := hc
  arch := arch B
  rhoC_arch := ha
  gal_arch := gal_arch B
  flag g := gal_induction B (fun k => IsFlag (rhoC k).val)
    ((flag_closed _).preimage (Units.continuous_val.comp hc)) g
    (fun p => by rw [map_mul, ha]; exact ((valid.flag p).gl_map _).gl_mul (hg _))
  ker g := ker_induction B (fun k => tblock (rhoC k).val = 1)
    (isClosed_eq (continuous_matrix fun i j =>
      (Units.continuous_val.comp hc).matrix_elem (.inr (.inr i)) (.inr (.inr j))) continuous_const)
    (fun p => by
      rw [ha]
      change (tblock (P.mon p).val).map (algebraMap ℤ _) = _
      rw [tblock_mon valid, Matrix.map_one _ (map_zero (algebraMap ℤ ZHat)) (map_one _)]) g

end ArithKit

namespace FlagData

variable {P : Probe B U F T} {rhoC : Γ B →* GL (U ⊕ F ⊕ T) ZHat}
  (D : FlagData P (kit B) rhoC)
  {A : Periods B (U ⊕ F ⊕ T)} {s : ℂ} {η : U ⊕ F ⊕ T → PowerSeries ℚ}
  (H : P.Complete A s η)

abbrev report : Report H.core D.rho := { D.rep H with }

variable [EtaleAnFacts] (arch_eq : D.arch = ArithKit.arch B)

include arch_eq

theorem mark {m} [NeZero m] (W : Lamp rhoC P.η m)
    {I : Type} {act : Γ B →* Equiv.Perm I} {label : I → F ⊕ T → ZMod m}
    (hlabel : (D.rep H).Labels m act label)
    {A : Cover B.line} (M : Model B act A) :
    ∃ mark : Mark H.core m A, (∀ i, mark.label (M.sheet i) = label i) ∧
      ∀ {y : TracePt B.line} {ev : ℚ⸨X⸩ → y.Ω} {decays} {read}, W.Agrees ev decays read →
        (∀ r j, decays ((mark.J r).coord A.basis j)) ∧
        ∀ r g i, ∑ j, ev ((mark.J r).coord A.basis j) * (M.atPath g i).val (A.basis j) =
          if readVec (read g) ⬝ᵥ label i = r then 1 else 0 := by
  choose J idem denom arch agree using fun (r : ZMod m) =>
    W.record' M (fun i v => readVec v ⬝ᵥ label i = r)
      (fun g i v => by rw [hlabel, D.read_dot H])
  let u := label ∘ M.sheet.symm
  have hu i : u (M.sheet i) = label i := congrArg label (M.sheet.symm_apply_apply i)
  refine ⟨⟨u, ?_, J, idem, denom, ?_⟩, hu, fun h => ⟨fun r => (agree r h).1, fun r => (agree r h).2⟩⟩
  · intro p x y h
    obtain ⟨i,rfl⟩ := M.sheet.surjective x
    obtain ⟨j,rfl⟩ := M.sheet.surjective y
    rw [hu, hu, M.mon p i j h, ← arch_eq, hlabel, ← (D.rep H).rhoMod_arch]
    rfl
  · intro r
    obtain ⟨δ,pos,eq⟩ := arch r
    refine ⟨δ,pos, fun x hx p hp z t h => ?_⟩
    obtain ⟨i,rfl⟩ := M.sheet.surjective z
    rw [hu]
    exact eq x hx p hp i t h

theorem fullMarks (hw : ∀ m [NeZero m], Nonempty (Lamp rhoC P.η m)) :
    (D.report H).FullMarks := by
  intro m _ A M
  obtain ⟨W⟩ := hw m
  obtain ⟨mark, eq, -⟩ := D.mark H arch_eq W ((D.report H).labels m) M
  exact ⟨mark, eq⟩

theorem packets {p : ℕ} [Fact p.Prime] {y : TracePt B.line}
    (ev : ℚ⸨X⸩ → y.Ω) (decays : ℚ⸨X⸩ → Prop) (read : Arrow B y → U ⊕ F ⊕ T → ℤ_[p])
    (hc : ∀ᶠ q in cofinite, (D.report H).Clear q)
    (hw : ∀ n, ∃ W : Lamp rhoC P.η (p ^ n),
      W.Agrees ev decays (fun g j => PadicInt.toZModPow n (read g j))) :
    (D.rep H).HasPackets ev decays (fun g => readVec (read g)) := by
  refine (D.report H).hasPackets _ _ _ hc ?_ ?_
  · intro I act A M g i j h
    have := M.mon g i j h
    erw [← arch_eq] at this
    exact this
  · intro n I _ act label h A M
    obtain ⟨W, hw⟩ := hw n
    obtain ⟨mark, eq, spec⟩ := D.mark H arch_eq W h M
    exact ⟨mark, eq, spec hw⟩

end FlagData

def ArithKit.Quiet {J : Type} [Fintype J] [DecidableEq J]
    (rhoC : Γ B →* GL J ZHat) (q : Nat.Primes) : Prop :=
  ∀ (g : Γ B), bad B q g → ∀ p ≠ q, GeneralLinearGroup.map (ZHat.proj p) (rhoC g) = 1

theorem mod_of_away {m : ℕ} [NeZero m] (q : Nat.Primes) (hq : q.val.Coprime m)
    (x y : ZHat) (h : ∀ p ≠ q, x p = y p) : ZHat.mod m x = ZHat.mod m y := by
  rw [ZHat.mod_eq, ZHat.dvd_iff]
  intro p
  rcases eq_or_ne p q with rfl|ne
  · have : IsUnit (m : ℤ_[p.val]) := by rwa [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    rw [Pi.natCast_apply]
    exact this.dvd
  · rw [Pi.sub_apply,h p ne,sub_self]
    exact dvd_zero _

theorem FlagData.clear {P : Probe B U F T} {rhoC : Γ B →* GL (U ⊕ F ⊕ T) ZHat}
    (D : FlagData P (kit B) rhoC)
    {A : Periods B (U ⊕ F ⊕ T)} {s : ℂ} {η : U ⊕ F ⊕ T → PowerSeries ℚ}
    (H : P.Complete A s η) {q : Nat.Primes} (h : Quiet rhoC q) : (D.report H).Clear q := by
  intro m _ hm g hg
  apply D.rhoMod_eq_one
  rw [← map_one (GeneralLinearGroup.map (ZHat.mod m))]
  ext i j
  exact mod_of_away q hm ((rhoC g).val i j) ((1 : GL _ ZHat).val i j) fun p hp =>
    congrArg (fun a => a.val i j) ((h g hg p hp).trans (map_one (GeneralLinearGroup.map (ZHat.proj p))).symm)

end OAI.NumberTheory.Transcendence.MeasureET
