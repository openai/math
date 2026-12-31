module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Motion
public import OAI.NumberTheory.Langlands.WeightMonodromy.Ascent
public import OAI.NumberTheory.Langlands.WeightMonodromy.Listen
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Roller
public import OAI.NumberTheory.Langlands.EN.HeatGrade
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.ArithmeticGeometry.Langlands.Adic.Degree
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Survey

/-!
# Aloft

Combine analytic shears with flight calculus, proving active motion.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open ArithmeticGeometry.Langlands
open EN MT Thread Adic

variable {G : Geo finiteKit} [Control G] [Split G]

private lemma joins [HeatGrade] [EmErrorTheorem]
    {Ω : Type} {H : Submodule ℝ (Ω → ℝ)} (j : JAction G H) :
    Joins j := by
  intro _ x y a b u v r
  obtain ⟨t,ht,h⟩ := a.cap
  obtain ⟨t',_,k⟩ := b.cap
  refine (j.inf_sup u v (t := max t t') (le_max_of_le_left ht)
    (fun s => ⟨a.low s, (h s).trans (Em.c_le_c _ _ (le_max_left ..))⟩)
    (fun s => ⟨b.low s, (k s).trans (Em.c_le_c _ _ (le_max_right ..))⟩) ?_).2
  convert H.sub_mem (H.add_mem a.rank b.rank) r using 1
  exact funext fun s => eq_sub_of_add_eq' (rk_sup_add_rk_inf (x s) (y s))

variable {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
    {d : Drift p} {q : d.Trial}

open scoped Echo.Console in
private lemma roll [EmErrorTheorem] [RollerAPI] (X : Input T G) (r : T.Rated)
    [Echo.Console (makeBank X)] [(makeOptic X).OK]
    (R : Reed (makeOptic X)) (j : JAction G q.J.h) (hj : X.Permute q.J q.R j) :
    Roll R j := by
  intro K σ w m n t ht i hi
  obtain ⟨k,A,a,b,hb,e⟩ := pilot w R m n ht i hi
  refine ⟨Stack p n A, inferInstance, inferInstance, _, b, a.even q, e, ?_⟩
  intro D _ _ v hv g hg
  refine by_shear j _ g (RollerAPI.shear X r j hj q.scale A n a.width
    a.nonneg a.energy a.mask a.cap (ALab.ofFinite D) g ?_)
  intro x
  obtain ⟨x,rfl⟩ := hv x
  obtain ⟨f,hf⟩ := hi x
  have l s : Stack.map p n A.embed (g s (v x)) =
      WChip.proj p n k (f.eval (w.z s)) := by
    rw [← AddMonoidHom.comp_apply, hg, ← hf]
    exact hb s x
  simp only [l]
  exact tint_subring w k n (ReadsStack.ring q.R q.τ n)
    (ReadsStack.teich (tint_reads w k)) (fun x => ReadsStack.const x) f

variable [EngineRoom] [BoxBranchAPI] [InputAPI] [OpticAPI] [RollerAPI] [HeatGrade]
    (ech : ∀ (B : Bank) [B.OK], Echo.Console B)
    (ree : ∀ {B : Bank} [B.OK] {p : ℕ} [Fact p.Prime] (O : Optic B p .base)
      [O.OK], Nonempty (Reed O))

include ech ree

private lemma glide {D : Jets G p} {adm : Admissibility p G} (h : Engine D adm) :
    Glide D adm := by
  obtain ⟨_,X,r,rfl,a⟩ := h
  have := (OpticAPI.base X r).ok
  have := ech (makeBank X)
  refine ⟨.mk _, ?_⟩
  obtain ⟨R,e⟩ := makeJets_eq (makeOptic X) (ree _)
  rw [e]
  intro K σ ρ hr d q c j z m
  have f : FrobeniusOK q := fun _ _ _ h _ => h.residue q.contact_pos
  exact smooth_flight (R := R) (q := q) (j := j) (joins j) (roll X r R j (a _ _ _ z)) m σ ρ hr f c

public theorem motion_proof : MotionAPI := by
  constructor
  intro _ gs _ _ G _ _ L p _ ds adm eng K a C σ phase h
  exact travel (eng.mono (fun _ e => glide ech ree e)) h

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
