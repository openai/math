module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Tableau
import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Completeness
import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.EffectiveSyntax
import OAI.NumberTheory.Transcendence.Eff.Determinism

/-!
# Effective chase

Proof search and the effective model search via chase.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic

open Effective

universe u

namespace Tableau

/-! ## Syntax -/

@[local effect] theorem can_plug :
    Can (ALL (S : Sig.{u}), INPUT (Γ : S.Ctx) (g : Guard S Γ) (x : Bundle S Γ),
      getE (plug g x)) := by
  unfold plug
  eff

@[local effect] theorem can_vars :
    Can (ALL (S : Sig.{u}), INPUT Γ : S.Ctx, getE (vars Γ)) := by
  unfold vars
  eff

@[local effect] theorem can_horn :
    Can (ALL (S : Sig.{u}), INPUT (Γ : S.Ctx) (g : Guard S Γ)
        (q : Atom S (Var Γ)), getE (horn g q)) := by
  unfold horn
  eff (full)

@[local effect] theorem can_refl :
    Can (ALL (S : Sig.{u}), INPUT i : S.I, getE (reflLaw i)) := by
  unfold reflLaw
  eff

@[local effect] theorem can_cancel :
    Can (ALL (S : Sig.{u}), INPUT i : S.I, getE (cancelLaw i)) := by
  unfold cancelLaw
  eff

@[local effect] theorem can_congrLaw :
    Can (ALL (S : Sig.{u}), INPUT (Γ : S.Ctx) (i : S.I) (f : S.Op Γ i), getE (congrLaw f)) := by
  unfold congrLaw
  eff

@[local effect] theorem can_logic :
    Can (ALL (S : Sig.{u}), S.data ⟶ₑ INPUT l : Law S, semi (logic l)) := by
  unfold logic
  eff

@[local effect] theorem can_aug :
    Can (ALL (S : Sig.{u}) (T : Thy S), S.data ⟶ₑ T.re ⟶ₑ INPUT l, semi (aug T l)) := by
  unfold aug
  eff

@[local effect] theorem can_occ :
    Can (ALL (S : Sig.{u}), INPUT (i : S.I) (t : Word S i), getE (occ t)) := by
  unfold occ
  eff

@[local effect] theorem can_bundleOcc :
    Can (ALL (S : Sig.{u}), INPUT (Γ : S.Ctx) (x : Bundle S Γ), getE (bundleOcc x)) := by
  unfold bundleOcc
  eff

@[local effect] theorem can_glyphOcc :
    Can (ALL (S : Sig.{u}), INPUT b : Glyph S, getE (glyphOcc b)) := by
  eff_intro S b
  eff_destruct! b with [i x y]
  rw [glyphOcc]
  eff

@[local effect] theorem can_condOcc :
    Can (ALL (S : Sig.{u}), INPUT c : Cond S, getE (condOcc c)) := by
  unfold condOcc
  eff

@[local effect] theorem can_bound :
    Can (ALL (S : Sig.{u}), INPUT (Γ : S.Ctx) (c : Cond S) (x : Bundle S Γ),
      getE (bound c x)) := by
  unfold bound
  eff

@[local effect] theorem can_child :
    Can (ALL (S : Sig.{u}), INPUT (Γ : S.Ctx) (c : Cond S) (x : Bundle S Γ)
      (a : Alt S Γ), getE (child c x a)) := by
  unfold child fresh
  eff

@[local effect] theorem can_subset :
    Can (ALL (S : Sig.{u}), S.data ⟶ₑ INPUT c d : Cond S, semi (c ⊆ d)) := by
  eff_intro S _ c d
  eff_change semi (∀ b ∈ c, b ∈ d)
  eff

/-! ## Derivation search -/

@[local effect] theorem can_justified :
    Can (ALL (S : Sig.{u}) (T : Thy S) (W : Type u) [ERep W],
      S.data ⟶ₑ T.re ⟶ₑ INPUT (target : W → Cond S) (p : List (Line S W)) (r : Line S W),
        semi (Justified T target p r)) := by
  eff_intro' S T W target p (r,input)
  obtain ⟨h,c,z⟩ := r
  eff_change getE h ∧ₑ getE c ∧ₑ getE z at input
  eff_destruct! z with [w] [j] <;> rw [Justified] <;> eff

@[local effect] theorem can_cert :
    Can (ALL (S : Sig.{u}) (T : Thy S) (W : Type u) [ERep W],
      S.data ⟶ₑ T.re ⟶ₑ INPUT (target : W → Cond S) (c : Cond S) (p : List (Line S W)),
        semi (Cert T target c p)) := by
  unfold Cert Checked
  eff

@[local effect] theorem can_der :
    Can (ALL (S : Sig.{u}) (T : Thy S) (W : Type u) [ERep W],
      S.data ⟶ₑ T.re ⟶ₑ enumerate W ⟶ₑ INPUT (target : W → Cond S) (c : Cond S),
        semi (Der T target c)) := by
  unfold Der
  eff

theorem slim_of_data (S : Sig.{u}) (h : Can S.data) : Slim S := by
  constructor
  · apply countable_of_enumerate <;> eff
  · intro i
    have : Countable (Σ j, Word S j) := by
      apply countable_of_enumerate <;> eff
    exact Function.Injective.countable (f := Sigma.mk i) (fun _ _ e => by simpa using e)

@[local effect] theorem can_proves :
    Can (ALL (S : Sig.{u}) (T : Thy S),
      S.data ⟶ₑ T.re ⟶ₑ INPUT (Γ : S.Ctx) (g : Guard S Γ) (p : Proof S Γ),
        semi (Proves T g p)) := by
  unfold Proves
  eff

theorem search :
    Can (ALL (S : Sig.{u}) (T : Thy S), S.data ⟶ₑ T.re ⟶ₑ proofs T) := by
  eff_intro S T data _ Γ g
  have slim := slim_of_data S data.can
  rw [valid_iff slim]
  eff_split
  · eff
  eff_split
  · eff
  eff_intro h
  eff_apply can_search _ _ h <;> eff

public theorem ProofSearch.of_hypotheses : ProofSearch.{u} :=
  ⟨fun _ T _ => sound T, search⟩

/-- Refutation search for inconsistency. -/
public theorem can_empty :
    Can (ALL (S : Sig.{u}) (T : Thy S),
      S.data ⟶ₑ T.re ⟶ₑ semi (∀ M : Str S, ¬ M.Models T)) := by
  eff_intro S T data _
  let target : PEmpty.{u+1} → Cond S := fun x => x.elim
  have leaf : Leaf (fun _ => False) target :=
    ⟨fun _ x => x.elim, fun _ h => False.elim h⟩
  have e : (∀ M : Str S, ¬ M.Models T) ↔ Der T target [] :=
    ⟨fun h => completeness (slim_of_data S data.can) leaf (fun M m _ => h M m),
     fun ⟨_,p⟩ M m => soundness leaf p M m⟩
  rw [e]
  unfold target
  eff

/-! ## Testing safety -/

@[local effect] theorem can_names :
    Can (ALL (S : Sig.{u}), S.data ⟶ₑ INPUT c : Cond S, finData (Names c)) := by
  eff_intro S _ c
  eff_split
  · eff
  eff_use (condOcc c).attach
  · eff
  · intro x
    exact List.mem_attach _ _

@[local effect] theorem can_solution :
    Can (ALL (S : Sig.{u}), S.data ⟶ₑ INPUT c : Cond S, getE (solution c)) := by
  unfold solution θ
  eff

@[local effect] theorem can_safe :
    Can (ALL (S : Sig.{u}) (T : Thy S), S.data ⟶ₑ T.re ⟶ₑ
      INPUT c : Cond S, semi (Safe T c)) := by
  eff_intro S T data _ c
  rw [safe_iff (slim_of_data S data.can)]
  eff

/-! ## Effective chase -/

abbrev Request {S : Sig.{u}} (r : Rule S) :=
  Inst S ⊕ Bundle S r.ctx

section
variable {S : Sig.{u}} (T : Thy S) (r : Rule S)

def demand (c : Cond S) : Request r → Prop
  | .inl j => wanted T c j
  | .inr x => inc (plug r.pre x) c

def accept (c : Cond S) : Request r → Prop
  | .inl j => answered c j
  | .inr x => Answered c r x

theorem mono : Fair.Mono inc (demand T r) := by
  refine ⟨inc_refl, fun _ _ _ => inc_trans, ?_⟩
  rintro x y (j|w) h d
  · exact (mono_wanted T).move x y j h d
  · exact inc_trans d h

end

@[local effect] theorem can_demand :
    Can (ALL (S : Sig.{u}) (T : Thy S), S.data ⟶ₑ T.re ⟶ₑ
      INPUT r c j, semi (demand T r c j)) := by
  eff_intro S T _ _ r c j
  eff_destruct! j with [i] [x]
  · rw [demand]
    unfold wanted inc
    eff
  · rw [demand]
    unfold inc
    eff

theorem can_answer :
    Can (ALL (S : Sig.{u}) (T : Thy S) (r : Rule S) (_ : Reach T r),
      S.data ⟶ₑ T.re ⟶ₑ INPUT (c : Cond S) (s : Rule S) (x : Bundle S s.ctx),
      ALL (_ : Good T r c) (_ : Enabled T r s) (_ : inc (plug s.pre x) c),
      FIND y, inc c y ∧ Good T r y ∧ Answered y s x) := by
  eff_intro S T r reach data _ c s x good hs sub
  eff_obtain a ha := can_search _ _
    (safe_child (slim_of_data S data.can) reach good s hs x sub)
  · eff
  · eff
  eff_use child c x a
  · eff
  · exact ⟨inc_child .., ⟨mobile_child good.1 s hs x sub a ha.1, ha.2⟩,
      answered_child c s x a ha.1⟩

theorem can_chain :
    Can (ALL (S : Sig.{u}) (T : Thy S) (r : Rule S) (_ : Reach T r),
      S.data ⟶ₑ T.re ⟶ₑ getE r ⟶ₑ
      FIND f, Fair.Chain inc (Good T r) (demand T r) (accept r) f) := by
  eff_intro S T r reach _ _ _
  eff_apply Fair.effective _ _ _ _ _ (accept r) (mono T r) [] (good_nil T r)
  · eff
  · eff
  · eff
  · eff
  · eff_intro c j good d
    eff_destruct! j with [i] [x]
    · eff_apply can_answer S T r reach c i.1.rule i.2 good (.inr ⟨_,d.1,rfl⟩) d.2 <;> eff (full)
    · eff_apply can_answer S T r reach c r x good (.inl rfl) d <;> eff
  · eff

namespace Branch

/-- Term representation. -/
@[implicit_reducible] def repr {S : Sig.{u}} (D : Branch S) (i) : ERep (D.carrier i) :=
  ⟨fun x => FIND t, D.project i t = x⟩

attribute [local instance] repr

theorem can_data :
    Can (ALL (S : Sig.{u}) (D : Branch S),
      S.data ⟶ₑ getE D.f ⟶ₑ @Str.data _ D.object (repr D)) := by
  eff_intro S D _ _
  eff_split
  · eff_intro i
    eff_change enumerate (D.carrier i) ∧ₑ semiEqE (D.carrier i)
    eff_split
    · eff_enum D.project i
      · exact D.surj i
      · eff
      · eff_intro t
        eff_use t
        · eff
        · rfl
    · eff_intro (x,hx) (y,hy)
      eff_obtain t ht := hx
      eff_obtain v hv := hy
      rw [← ht, ← hv, D.project_eq]
      unfold rel FactAt
      eff
  · eff_intro Γ i r (x,hx)

    eff_obtain w hw := Tup.can_find S.I (Word S) Γ (fun j t => D.project _ t = x.get j)
    · eff_intro j
      eff_apply hx j
      eff
    eff_use (.op r w)
    · eff
    · rw [← D.op_project]
      have e : w.map D.project = x := Tup.ext fun j => (Tup.get_map _ _ _).trans (hw j)
      rw [e]

end Branch

theorem chase : Chase.{u} := by
  eff_intro S T r reach _ _ _
  eff_obtain f hf := can_chain S T r reach
  · eff
  · eff
  · eff
  have sat : SaturatedT f (aug T) :=
    fun l hl i x sub => hf.met i (.inl ⟨l,x⟩) ⟨hl,sub⟩
  let D : Branch S := ⟨f,hf.mono,fun l hl => sat l (.inr hl)⟩
  eff_use D.object
  eff_split
  · eff_use D.repr
    eff_apply Branch.can_data S D
    · eff
    · eff_change getE f
      eff
  · exact ⟨D.models T (fun l hl => sat l (.inl hl)),
      D.obeys r (fun i x sub => hf.met i (.inr x) sub)⟩

end Tableau

public theorem Chase.of_hypotheses : Chase.{u} :=
  Tableau.chase
