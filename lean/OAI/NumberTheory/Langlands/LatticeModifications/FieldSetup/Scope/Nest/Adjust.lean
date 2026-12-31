module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Whirl
public import OAI.NumberTheory.Langlands.LatticeModifications.Native

/-!
# Changing a displacement by a fixed marking shift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}

open MGL Filter _root_.Topology Tags.String

variable {l : S.Scope p}

def relabel (j : l.J) (e : AutoSpace S.n F) :=
  letI := l.action
  MulOpposite.op j⁻¹ • e

def Bounded (j : l.J) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ,
    (∀ e ∈ S.levels n, relabel j e ∈ S.levels m) ∧
    (∀ {q : l.Quake} {s} {x : q.String s}, x.Bounded n → (q.shift j x).Bounded m)

private lemma small {U} (hU : U ∈ 𝓝 (1 : l.J)) (j : l.J) :
    {k | j⁻¹ * k * j ∈ U} ∈ 𝓝 (1 : l.J) := by
  have h : Tendsto (fun k => j⁻¹ * k * j) (𝓝 1) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := j⁻¹) |>.mul (@tendsto_id _ (𝓝 (1 : l.J))) |>.mul
      (tendsto_const_nhds (x := j)))
  exact h hU

lemma adjust {t : l.Nest} {h : t.Ready} {D} {h' : Ready { t with D := D }}
    {z₀ : S.Timbre p} {Z : Finset ℕ} {w : Gale.Arrays S Z} {k : Z} {n} {ε}
    (j : l.J) (bj : Bounded j)
    (shift : ∀ z B e s,
      (t.pose h z B (relabel j e)).string s =
      (t.cue z).shift j ((pose _ h' z B e).string s))
    (hw : Whirls _ h' z₀ w k n ε) :
    Whirls t h z₀ w k n ε := by
  obtain ⟨P,hP,N,n',hw⟩ := hw
  obtain ⟨m,b₁,b₂⟩ := bj n'
  refine ⟨P,hP,N,m,fun κ => ?_⟩
  obtain ⟨L,r,U,hU,list,fin,low⟩ := hw κ
  refine ⟨L,r,_,small hU j,list,fin,fun v tag rain allowed H hH f b cl => ?_⟩
  obtain ⟨e,he,B,hB,all⟩ := low v tag rain allowed H hH f b cl
  refine ⟨relabel j e,b₁ e he,B,hB,fun i hi => ?_⟩
  obtain ⟨x,tier,off,label,cheap,sync⟩ := all _ hi
  refine ⟨x.remark (fun _ => j), ?_,off,?_,?_,?_⟩
  · intro z
    exact ⟨b₁ _ (tier z).label, fun s => b₂ ((tier z).bound s)⟩
  · exact congrArg (relabel j) label
  · rwa [cl.invariant]
  · intro s
    rw [shift]
    have synced := ((v.quake k).synch_shift j).mpr (sync s)
    rw [← Quake.shift_mul _ j (j⁻¹*i*j), show j * (j⁻¹*i*j) = i*j by group,
      Quake.shift_mul] at synced
    exact synced

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest
