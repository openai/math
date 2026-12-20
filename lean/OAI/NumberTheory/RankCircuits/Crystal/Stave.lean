module
public import OAI.NumberTheory.RankCircuits.Crystal.Rain
public import OAI.NumberTheory.RankCircuits.Crystal.SumMist
public import OAI.NumberTheory.RankCircuits.EC.Reserve

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Stave
variable {E : Env} (J : Job E)
local notation "G" => Grid J.d

open scoped SumMist

def index (d : ℕ) : Fin d → G :=
  if h : d ≤ J.d^2 then
    (Fintype.equivFin G).symm ∘ Fin.castLE (by simpa [Grid.card] using h)
  else fun _ => 0

lemma injective {d} (hd : d ≤ J.d^2) : Function.Injective (index J d) := by
  rw [index,dite_eq_left hd]
  exact (Equiv.injective _).comp (Fin.castLE_injective _)

def vine (x : G) := E.T.zeta (x.val+J.b)

abbrev Leaf (d : ℕ) := Option (Fin d × Fin d)

def leaf {d} (i : Leaf d) (x : G) : ℂ :=
  match i with
  | none => 1
  | some (i,j) => vine J (x+index J d i) - vine J (x+index J d j)

abbrev Pair (k : ℕ) := {p : Fin (k+1) × Fin (k+1) // p.1.val + p.2.val ≤ k}

abbrev Cluster (d e k : ℕ) := Leaf d × Leaf e × Pair k

def cluster {d e k} (i : Cluster d e k) (t : G × G) : ℂ :=
  leaf J i.1 t.1 * leaf J i.2.1 t.2 *
    (vine J t.1 ^ i.2.2.val.1.val * vine J t.2 ^ i.2.2.val.2.val)

variable {d e k : ℕ}

lemma count (hd : d ≤ J.d^2) (he : e ≤ J.d^2) (hk : k ≤ J.d^2) :
    Fintype.card (Cluster d e k) ≤ J.d^20 := by
  have lim : Fintype.card (Pair k) ≤ (k+1)*(k+1) :=
    (Fintype.card_subtype_le _).trans (by simp)
  simp only [Cluster,Leaf,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  mist only [lim,hd,he,hk,J.d_large]

lemma vine_grid (x : G) : x.val + J.b ∈ grid J.fullN :=
  (grid _).add_mem (Rain.gridL x) J.b_full_grid

lemma vine_mem (x) : vine J x ∈ J.S :=
  J.zeta_mem (E.grid_level _ (vine_grid ..)) (torsion_of_grid (vine_grid ..))

lemma leaf_mem (i : Leaf d) (x) : leaf J i x ∈ J.S := by
  rcases i with _ | ⟨a,b⟩
  · exact J.S.one_mem
  · exact J.S.sub_mem (vine_mem ..) (vine_mem ..)

lemma mem (i : Cluster d e k) (t) : cluster J i t ∈ J.S :=
  J.S.mul_mem (J.S.mul_mem (leaf_mem ..) (leaf_mem ..))
    (J.S.mul_mem (J.S.pow_mem (vine_mem ..) _) (J.S.pow_mem (vine_mem ..) _))

lemma vine_clear (x) : E.Clear ((J.k:ℝ)^4) (vine J x) := J.zeta_clear (vine_grid ..)

lemma leaf_clear (i : Leaf d) (x) : E.Clear (1+(J.k:ℝ)^4) (leaf J i x) := by
  rcases i with _ | ⟨a,b⟩
  · exact (Base.Clear.one _).mono (by positivity)
  · exact (vine_clear J _).add (vine_clear J _).neg

def twine (k : ℕ) := (4+k)*J.k^4

lemma clear (i : Cluster d e k) (t) : E.Clear (twine J k) (cluster J i t) := by
  rcases i with ⟨a,b,⟨⟨m,n⟩,h⟩⟩
  change m.val+n.val ≤ k at h
  refine (((leaf_clear J a _).mul (leaf_clear J b _)).mul
    (((vine_clear J _).pow m.val).mul ((vine_clear J _).pow n.val))).mono ?_
  rw [←add_mul]
  unfold twine
  push_cast
  rw [add_mul 4]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))
  linarith only [show 1 ≤ (J.k:ℝ)^4 by mist only [J.k_large]]

def read {d e k} (i : Cluster d e k) (t) := J.read (cluster J i t)

lemma incl (i : Cluster d e k) (t) : J.incl (read J i t) = cluster J i t :=
  J.incl_read (mem ..)

lemma cost (i : Cluster d e k) (t) : (twine J k • J.reserve).Cost (read J i t) :=
  J.reserve_cost (by rw [incl]; exact clear J i t)

def mix (x : Cluster d e k → ℂ) (t) := ∑ i, cluster J i t * x i
def press (x : Cluster d e k → J.K) (t) := ∑ i, read J i t * x i

lemma pour (x : Cluster d e k → J.K) (t) : J.incl (press J x t) = mix J (J.incl ∘ x) t :=
  by simp [mix,press,incl]

end Stave
end OAI.NumberTheory.RankCircuits.Crystal
