module

public import OAI.NumberTheory.Langlands.LatticeModifications.WardenHop
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam.RoamString
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# Affinoid changing of scenes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Campaign Wall

open Roam Polynomial

namespace Wall.Roam

private lemma wipe {G : Ground} (F : FieldOver G) {t : unitBall F.K} (small : ‖t‖ < 1)
    {z} {q : G.k[X]} {N} (h : lockAt F z t q N) (e : ℕ) (dv : X ^ e ∣ q)
    (deep : ∀ n, N = some n → e < (n : ℕ)) :
    ∃ b : unitBall F.K, F.residue b = q.coeff e ∧
      G.p - WittVector.teichmuller G.p (t ^ e) * WittVector.teichmuller G.p b = z.α := by
  obtain ⟨x,h⟩ := h
  obtain ⟨q,rfl⟩ := dv
  have zero := F.residue_eq_zero.mpr small
  rcases show ∃ y, Precision.power t N = t ^ e * (t * y) by
    cases N with
    | none => exact ⟨0, by simp [Precision.power]⟩
    | some n =>
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (deep n rfl)
      exact ⟨_, by rw [Precision.power, hm, pow_add, pow_succ, mul_assoc]⟩
    with ⟨y,ey⟩
  refine ⟨aeval t q + t * y * x, ?_, ?_⟩
  · rw [map_add,map_mul,map_mul,zero,zero_mul,zero_mul,add_zero,coeff_X_pow_mul',
        ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
    change _ = aeval 0 q
    rw [← aeval_algHom_apply,zero]
  · rw [h,map_mul,map_pow (aeval t),aeval_X,ey, mul_assoc (t ^ e), ← mul_add,map_mul]

end Wall.Roam

namespace Rise

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
  {D : Diadem g} {k : Crown D} {z : g.Tags}
  (leg : ∀ i, (g.quake z i).Legal) (u : B → Bool)

private abbrev sides (g : Rise l B) (i : B) : Exchange.Sides S.n S.Emb S.Leg :=
  let a := g.y i
  ⟨S.aux,a.order,a.step,a.rank_one,a.nodup,a.mem,l.perm⟩

omit [Fintype B] [DecidableEq B] in
private lemma turn (op : D.Opens) (fit : D.Fits z) (i : B) (s) :
    Turn l.field (g.sides i) (z i) s false := by
  cases s
  · exact .inl rfl
  rcases op i with h | ⟨x,y,e,⟨l',r,s,t⟩,dx,dy,ne,ex,ey⟩
  · exact .inl (Eq.symm h)
  obtain ⟨a,ca,ea⟩ := wipe _ D.stamp.small (fit _ _) _ dx ex
  obtain ⟨b,cb,eb⟩ := wipe _ D.stamp.small (fit _ _) _ dy ey
  refine .inr ⟨y,x,⟨l',r,t,s⟩,⟨_,_,_⟩,eb,ea, ?_, pow_ne_zero _ D.stamp.nonzero, ?_⟩
  · have r : l.field.residue (a-b) ≠ 0 := by rwa [map_sub,ca,cb,sub_ne_zero]
    have : IsUnit (a-b) := unitBall.isUnit_iff.mpr (le_antisymm (a-b).property
      (not_lt.mp (mt l.field.residue_eq_zero.mpr r)))
    rw [WittVector.isUnit_iff_coeff_zero]
    let w := WittVector.teichmuller p.val (R := unitBall l.field.K)
    change IsUnit (WittVector.constantCoeff (w a - w b))
    rw [map_sub]
    exact this
  · change ‖D.stamp.t ^ e.1‖ < 1
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) D.stamp.small e.pos.ne'

open FieldSetup.Scope.Quake

omit [Fintype B] [DecidableEq B] in
private lemma align (leg : ∀ i, (g.quake z i).Legal) (i : B) (s) (x : (g.quake z i).Pair)
    (y) (h : Aligned (S := g.sides i) (f := z i) (Q := l.field.osc)
      (s := s) (t := false) (x.string s) y) : x.string false = y := by
  cases s
  · exact Tags.String.ext (funext fun _ => h.2 _ _ (List.Perm.refl _)) (funext h.1)
  let a : (g.quake z i).Pair := ⟨Bool.rec y (x.string true), x.label,
    fun j => (h.1 j).symm, fun j k e => (h.2 k j e.symm).symm⟩
  have e : x = a := (Open.complete (leg i).orders true).injective rfl
  rw [e]

private lemma hopped (x : (g.scene u z).Tune l.field.osc)
    (y : (g.scene g.base z).Tune l.field.osc)
    (h : ∀ i, Aligned (S := g.sides i) (f := z i) (Q := l.field.osc)
      (s := u i) (t := false) (x i).string (y i).string) :
    hop u x.toFramed.strings leg = y.toFramed.strings := by
  obtain ⟨w,e⟩ := strings_surjective leg u x.toFramed.strings
  rw [← e, hop_eq]
  funext i
  apply align leg i (u i) (w i)
  erw [show (w i).string (u i) = (x i).string from congrFun e i]
  exact h i

lemma tunes {A : House l.field.K} (sol : Exchange.LocalSolve)
    (op : D.Opens) (fit : D.Fits z)
    (x : (g.scene u z).Tune (l.field.perf A)) :
    Around A fun d => ∃ y : (g.scene g.base z).Tune (l.field.perf d.obj),
      ∀ s, hop u (x.map (l.field.eval (s.comp d.res))).toFramed.strings leg =
        (y.map (l.field.eval s)).toFramed.strings := by
  apply (switch (F := l.field) (A := A) g.sides z u g.base x sol (fun i => turn op fit i _)).mono
  intro d h
  choose y hy using h
  refine ⟨y,fun s => ?_⟩
  rw [← FieldOver.eval_mapPerf,Scene.Tune.map_comp]
  exact hopped _ _ _ _ (fun i => (hy i).frames _)

end Rise

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
  {D : Diadem g} {k : Crown D} {z : g.Tags}
  (leg : ∀ i, (g.quake z i).Legal) (u : B → Bool)

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

theorem Crown.flips (sol : Exchange.LocalSolve) (fit : D.Fits z) (X : D.Rig)
    (h : ∀ d, Sticker.Shown ((k.lamp X z).post d)) :
    k.Flips u X leg := by
  intro d A x
  apply clear
  apply (Rise.tunes leg u sol k.opens fit x).mono
  rintro e ⟨y,hy⟩
  unfold Crown.flip
  simp_rw [hy]
  exact h d _ y

end OAI.NumberTheory.Langlands.LatticeModifications
