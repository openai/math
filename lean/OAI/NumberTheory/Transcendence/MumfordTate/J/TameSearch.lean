module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameAssembly
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameSeparate
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Symbolic
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec

/-!
# Search for the separating tests

1. Search for a signature realizable over ℂ.
2. Transfer realizability to qbar.
3. Search for tests over qbar.
4. Transfer this realization, back to ℂ and to residue fields
   with an effective threshold.

All ACF steps use symbolic describability of the separation condition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame

open Groups Matrix ACF Effective

local macro "FINITE_" n:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n], finData $n ⟶ₑ $t)

variable [Logic]

@[effect] lemma Test.sd_eval :
    Can (FINITE_ n, FINITE_ m, INPUT d, ALL w,
      mapper₂ w (fun (r : Test n m d w.K) x => r.eval x)) := by
  unfold eval letters
  acf_eff

mk_iff_of_inductive_prop OAI.NumberTheory.Transcendence.MumfordTate.J.Tame.Test.Valid OAI.NumberTheory.Transcendence.MumfordTate.J.Tame.Test.valid_iff
mk_iff_of_inductive_prop OAI.NumberTheory.Transcendence.MumfordTate.J.Tame.Signature.Separates
  OAI.NumberTheory.Transcendence.MumfordTate.J.Tame.Signature.separates_iff

@[effect] lemma Test.sd_passes :
    Can (FINITE_ n, FINITE_ m, INPUT (d : ℕ) (v : m → ℤ), ALL w,
      mapper₂ w (fun (r : Test n m d w.K) => r.Passes v)) := by
  unfold Passes
  acf_eff

@[effect] lemma Test.sd_valid :
    Can (FINITE_ n, FINITE_ m, INPUT (d : ℕ) (v : m → ℤ) (G : Model n), ALL w,
      mapper₂ w (fun (r : Test n m d w.K) => r.Valid v G)) := by
  eff_intro' n m d v G w Γ r μ
  beta_reduce
  rw [valid_iff]
  acf_eff

@[effect] lemma Signature.sd_separates :
    Can (FINITE_ n, INPUT (s : Signature) (G : Model n), ALL w,
      mapper₂ w (fun (r : s.Family n w.K) => s.Separates r G)) := by
  eff_intro' n s G w Γ r μ
  beta_reduce
  rw [separates_iff]
  simp only [DFunLike.ext_iff]
  acf_eff

def Test.interpret {n m : Type} [DecidableEq m] [Fintype m] {d : ℕ}
    (w : World) (r : Test n m d qbar) : Test n m d w.K :=
  (fun a => (r.1 a).map w.ι, w.gl r.2)

@[effect] lemma Test.sd_interpret :
    Can (FINITE_ n, FINITE_ m, INPUT (d : ℕ) (r : Test n m d qbar), ALL w,
      constSym w (r.interpret w)) := by
  unfold interpret
  acf_eff

lemma Signature.present_family :
    Can (FINITE_ n, INPUT s : Signature, ALL w, present w (s.Family n w.K)) := by
  eff_intro' n s w
  eff_apply present_params w (s.Family n w.K) Set.univ
    (Σ i, (Word n (s.degree i) ⊕ Bool) × Fin (s.dim i) × Fin (s.dim i))
    (fun f i => (fun a => .of fun j k => f ⟨i, .inl a, j, k⟩,
      makeUnit (.of fun j k => f ⟨i, .inr false, j, k⟩) (.of fun j k => f ⟨i, .inr true, j, k⟩)))
  · rw [Set.range_eq_univ]
    intro r
    refine ⟨fun ⟨i, a, j, k⟩ => a.elim (fun b => (r i).1 b j k)
      (fun b => glEntries (r i).2 (b, j, k)), funext fun i => Prod.ext rfl (makeUnit_val (r i).2)⟩
  · eff
  · acf_eff

variable [Transfer] [Chevalley] [StructureTheory]

lemma can_signature :
    Can (FINITE_ n, INPUT (G : Model n) (μ : Cochar n qbar),
      ALL (_ : G.IsGroup ℂ) (_ : ∀ t, (μ.base ℂ).hom t ∈ G.pts ℂ),
      FIND s : Signature, ∃ r, s.Separates r G μ) := by
  eff_intro' n G μ hg hm
  eff_obtain s hs : FIND s : Signature, ∃ r, s.Separates r G (μ.base ℂ)
  · eff_search
    · exact exists_separates hg hm
    · eff
    eff_intro s
    eff_apply can_semi_of_decide
    eff_apply Transfer.decide
    acf_eff [Signature.present_family]
  let P (w : World) := ∃ r, s.Separates r G (μ.1, w.gl μ.2)
  eff_have hp : describe P
  · acf_eff [Signature.present_family]
  eff_use s
  · eff
  have hc := Transfer.alg P hp.can
  unfold P at hc
  rw [World.gl_complex, World.gl_alg] at hc
  exact hc.mp hs

theorem TestSearch.assemblyStep [EnumQbar] : TestSearch where
  algorithm := by
    eff_intro' n G μ hg hm
    eff_obtain s hs := can_signature n G μ hg hm
    · eff
    · eff
    · eff
    let P (r : s.Family n qbar) (w : World) :=
      s.Separates (fun i => (r i).interpret w) G (μ.1, w.gl μ.2)
    eff_obtain r hr : FIND r, P r World.alg
    · eff_search
      · obtain ⟨r, hr⟩ := hs
        refine ⟨r, ?_⟩
        have a : (fun i => (r i).interpret World.alg) = r :=
          funext fun i => Prod.ext rfl (World.gl_alg _)
        unfold P
        rw [a, World.gl_alg]
        exact hr
      · eff
      eff_intro r
      eff_apply can_semi_of_decide
      eff_apply Transfer.decide_alg
      acf_eff
    eff_have hp : describe (P r)
    · acf_eff
    eff_obtain b hb := Transfer.spread (P r)
    · eff_apply hp
    eff_use ⟨s, r, b⟩
    · eff
    have hc := (Transfer.alg (P r) hp.can).mpr hr
    show Cert G μ s r b
    constructor
    · have c : (fun i => (r i).interpret World.complex) =
          fun i => (r i).map (algebraMap qbar ℂ) :=
        funext fun i => Prod.ext rfl (World.gl_complex _)
      unfold P at hc
      rw [c, World.gl_complex] at hc
      exact hc
    · intro p ι hp i j
      have u := (hb p hp ι).mp hc
      have r' : (fun k => (r k).interpret (World.residue p ι)) =
          fun k => reduceTest ι (r k) :=
        funext fun k => Prod.ext rfl (World.gl_residue (j k).2.int)
      unfold P at u
      rw [r', World.gl_residue i.int] at u
      exact u

end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame
