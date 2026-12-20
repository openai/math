module
public import OAI.NumberTheory.RankCircuits.Pas.Block.Paint
public import OAI.NumberTheory.RankCircuits.Pas.Axis.Compress

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

namespace Port

variable {S I : Type*} [Fintype S] [Fintype I]
variable {m : ℕ}
variable {R : Type*} [Ring R]

def sieve (x : Port S (Fin m)) (L M : ℤ → Matrix I I R) (t : S → ℤ) :
    Matrix (S × I) (S × I) R :=
  let E := strandZ I R (x.vary fun s => shiftM m (t s))
  bundle (fun s => M ((x.get s : ℤ) + t s)) * E * bundle (fun s => L (x.get s)) - E

lemma sieve_defect [DecidableEq S] [DecidableEq I]
    (x : Port S (Fin m)) (L M : ℤ → Matrix I I R) (t : S → ℤ) :
    x.sieve L M t = Matrix.comp _ _ _ _ _ (x.portDefect L M t) := by
  simp only [sieve, strandZ, strand_icast, bundle_comp, ← comp_mul]
  rfl

def denMatrix (S : Type*) (m : ℕ) : Matrix S S ℤ := by
  classical
  exact denom m • 1

omit [Fintype S] in
lemma denMatrix_cast [DecidableEq S] :
    icast R (denMatrix S m) = denom m • 1 := by
  ext; simp [denMatrix,icast_apply,Matrix.one_apply]

variable {K : Type*} [Field K] {p : Nat.Primes} {w : FinEmb K p}
variable {L M : ℤ → Matrix I I K}


lemma tin_sieve (hL : ∀ k, TinMat w (L k)) (hM : ∀ k, TinMat w (M k))
    (x : Port S (Fin m)) (t : S → ℤ) : TinMat w (x.sieve L M t) :=
  .sub (.mul (.mul (tinMat_bundle (fun _ => hM _)) (tinMat_strandZ _ _ _))
    (tinMat_bundle (fun _ => hL _))) (tinMat_strandZ _ _ _)

lemma clip_sieve (hL : ∀ k, TinMat w (L k)) (hM : ∀ k, TinMat w (M k)) (e : ℕ)
    (x : Port S (Fin m)) (t : S → ℤ) :
    clipMat w e (x.sieve L M t) = x.sieve (clipMat w e ∘ L) (clipMat w e ∘ M) t := by
  let l := tinMat_bundle (fun s => hL (x.get s))
  let n := tinMat_bundle (fun s => hM ((x.get s : ℤ) + t s))
  let d := tinMat_strandZ w I (x.vary fun s => shiftM m (t s))
  unfold sieve; dsimp
  rw [clipMat_sub _ ((n.mul d).mul l) d,clipMat_mul _ (n.mul d) l,
    clipMat_mul _ n d,clipMat_bundle,clipMat_bundle,clipMat_strandZ]


omit [Fintype I] in
lemma mahler_clip_periodic (w : FinEmb K p) (e : ℕ)
    (h : Function.Periodic L p.val) :
    IsMahler (p.val*e) (clipMat w e ∘ L) := by
  refine isMahler_periodic p.prop (h.comp _) ?_
  ext
  simp [nsmul_eq_mul,tint_pow]


omit [Fintype S] in
def coinCut (x : Port S (Fin (2*m))) (s : S) : ℤ :=
  coinShift m ((x.sub (coin m)).get s)

lemma clip_sieve_eq [DecidableEq I] (p : Nat.Primes)
    (x : Port S (Fin (2*m))) (t : ℤ) (e : ℕ) (h : p.val * e ≤ m+1) :
    ∃ A B : Matrix S S ℤ, ∀ (w : FinEmb K p) (L M : ℤ → Matrix I I K),
    (∀ k, TinMat w (L k)) → (∀ k, TinMat w (M k)) →
    Function.Periodic L p.val → Function.Periodic M p.val →
    (∀ k, M k * L k = 1) →
    clipMat w e (strandZ I K (denMatrix S (2*m)) * x.sieve L M (fun _ => t)) =
      clipMat w e (strandZ I K A * (x.sub (half m)).sieve L M x.coinCut * strandZ I K B) := by
  classical
  obtain ⟨A,B,g⟩ := x.portDefect_compression t
  refine ⟨A,B,fun w L M hl hm pl pm inv => ?_⟩
  have c := g ((mahler_clip_periodic w e pl).mono h) ((mahler_clip_periodic w e pm).mono h)
    (by
      intro k
      rw [Function.comp_apply,Function.comp_apply,
        ← clipMat_mul _ (hm k) (hl k),inv,clipMat_one])

  let small := tin_sieve hl hm (x.sub (half m)) x.coinCut
  rw [clipMat_mul _ (tinMat_strandZ _ _ _) (tin_sieve hl hm x _),
    clipMat_mul _ ((tinMat_strandZ _ _ _).mul small) (tinMat_strandZ _ _ _),
    clipMat_mul _ (tinMat_strandZ _ _ _) small]
  simp only [clipMat_strandZ,clip_sieve hl hm]
  simp only [sieve_defect,strandZ,strand_icast,← comp_mul]
  rw [denMatrix_cast,smul_mul_assoc,one_mul,c]
  rfl

end Port
end OAI.NumberTheory.RankCircuits.Pas
