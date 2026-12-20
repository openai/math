module
public import OAI.NumberTheory.RankCircuits.Crystal.Stave
public import OAI.NumberTheory.RankCircuits.Crystal.Primitive

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet Stave
local notation "G" => Grid J.d

variable {d : ℕ}

def twig (i : Fin d) := r.pin.shift (Stave.index J d i)
def bunch (d) := Finset.univ.val.map (r.twig (d:=d))

lemma card_bunch (d) : (r.bunch d).card = d := by simp [bunch]

lemma twig_mem (i : Fin d) : r.twig i ∈ r.bunch d := by simp [bunch]

lemma nodup_bunch (hd : d ≤ J.d^2) : (r.bunch d).Nodup := by
  apply Multiset.Nodup.map _ Finset.univ.2
  intro i j e
  exact Stave.injective J hd (Subtype.ext (add_right_cancel (congrArg Pole.val e)))

lemma leaf_some (i j : Fin d) :
    leaf J (some (i,j)) = r.page.η (r.twig i) - r.page.η (r.twig j) := by
  funext x
  simp [twig,η,leaf,vine,add_assoc,pin]

lemma mild_leaf (i : Leaf d) : Mild (r.bunch d) (leaf J i) := by
  rcases i with _ | ⟨i,j⟩
  · exact mild_one
  · rw [r.leaf_some]
    exact mild_zeta_mem (r.twig_mem _) (r.twig_mem _)

lemma leaf_hull (hd : d < J.d^2) {f} (h : Mild (r.bunch d) f) :
    Hull r.p (Set.range (leaf (d:=d) J)) f := by
  refine (h.simple (by rw [card_bunch];exact hd) (r.nodup_bunch hd.le)).mono ?_
  rintro _ (rfl|⟨a,ha,b,hb,rfl⟩)
  · exact ⟨none,rfl⟩
  simp [bunch] at ha hb
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨_, r.leaf_some i j⟩

def Kernel (d : ℕ) (f : G → ℂ) : Prop :=
  ∃ i : Leaf d, ∃ m : ℕ, f = leaf J i * r.page.bead r.pin^m

lemma convert (hd : d+2 < J.d^2) :
    ∃ b, (∀ t, r.p.Tight 0 (b t)) ∧ ∀ {f}, (crystal r.pin).At d f →
      Hull r.p (r.Kernel (d+2)) (b*f) := by
  obtain ⟨b,unit,h⟩ := shift_basket (Multiset.replicate d r.pin) (r.bunch (d+2))
    (by rw [card_bunch,Multiset.card_replicate])
  refine ⟨b,unit,fun hf => Hull.mul_right hf ?_⟩
  rintro _ ⟨g,m,hg,rfl⟩
  rw [←mul_assoc]
  apply (r.leaf_hull hd (h hg)).mul_left
  rintro _ ⟨i,rfl⟩
  exact .basic ⟨i,m,rfl⟩

variable {e : ℕ}

def Barrel (d e : ℕ) (f : G × G → ℂ) : Prop :=
  ∃ x y, r.Kernel d x ∧ r.Kernel e y ∧ f = (x ∘ Prod.fst)*(y ∘ Prod.snd)

private lemma stretched {p : Fog} {X Y : Type*} {f} {D : (Y → ℂ) → Prop}
    (h : Hull p D f) (k : X → Y) :
    Hull p (fun g => ∃ u, D u ∧ g = u ∘ k) (f ∘ k) :=
  h.pull k fun hu => .basic ⟨_,hu,rfl⟩

lemma barrel (hd : d+2 < J.d^2) (he : e+2 < J.d^2) :
    ∃ b, (∀ t, r.p.Tight 0 (b t)) ∧ ∀ {f}, (stone r.pin r.pin).At (d,e) f →
      Hull r.p (r.Barrel (d+2) (e+2)) (b*f) := by
  obtain ⟨x,xu,a⟩ := r.convert hd
  obtain ⟨y,yu,b⟩ := r.convert he
  refine ⟨(x ∘ Prod.fst)*(y ∘ Prod.snd), fun t => (xu t.1).mul₀ (yu t.2),
    fun h => Hull.mul_right h ?_⟩
  rintro _ ⟨f,g,hf,hg,rfl⟩
  change Hull _ _ (_*((f ∘ Prod.fst)*(g ∘ Prod.snd)))
  rw [mul_mul_mul_comm]
  refine (stretched (a hf) Prod.fst).mul (stretched (b hg) Prod.snd) ?_
  rintro _ _ ⟨u,hu,rfl⟩ ⟨z,hz,rfl⟩
  exact .basic ⟨u,z,hu,hz,rfl⟩

lemma barrel_trunc (k : ℕ) {f} (h : r.Barrel d e f) :
    Through r.p k (Set.range (cluster (d:=d) (e:=e) (k:=k) J)) f := by
  obtain ⟨_,_,⟨i,m,rfl⟩,⟨j,n,rfl⟩,rfl⟩ := h
  by_cases hi : k ≤ m+n
  · refine Through.tiny fun t => ?_
    have v₁ := (r.mild_leaf i).bd t.1
    have v₂ := (r.mild_leaf j).bd t.2
    exact ((v₁.lmul ((bead_low r.pin _).pow m)).mul
      (v₂.lmul ((bead_low r.pin _).pow n))).mono (by omega)
  let q : Cluster d e k := ⟨i,j,⟨⟨⟨m,by omega⟩,⟨n,by omega⟩⟩,by dsimp; omega⟩⟩
  apply Hull.through
  have low : r.p.B 0 r.s := r.p.ble.mpr r.small.2.le
  convert (Hull.basic (p:=r.p) (D:=Set.range (cluster J)) (f:=cluster J q) ⟨q,rfl⟩).smul
    (low.pow₀ (m+n)) using 1
  ext t
  change leaf J i t.1 * (r.s*vine J t.1)^m * (leaf J j t.2 * (r.s*vine J t.2)^n) =
    r.s^(m+n) * (leaf J i t.1 * leaf J j t.2 * (vine J t.1 ^ m * vine J t.2 ^ n))
  rw [pow_add,mul_pow,mul_pow]
  ring

lemma filter (k : ℕ) {f} (h : Hull r.p (r.Barrel d e) f) :
    ∃ x : Cluster d e k → ℂ, (∀ i, r.p.B 0 (x i)) ∧
      ∀ t, r.p.Same k (mix J x t) (f t) := by
  obtain ⟨g,hg,b⟩ := h.through.trans (fun hb => r.barrel_trunc k hb)
  obtain ⟨x,hx,rfl⟩ := hg.decode' (cluster J) (fun h => h)
  refine ⟨x,hx,fun t => ?_⟩
  simpa [mix,mul_comm] using (b t).symm

lemma harvest {j n : ℕ} {f : G × G → ℂ} (hn : 0 < n)
    (hd : d+2 < J.d^2) (he : e+2 < J.d^2)
    (val : ∀ t, r.p.B 0 (f t)) (rep : (r.quad (j+n)).Fr (d,e) (fun t => r.s^j * f t)) :
    ∃ x : Cluster (d+2) (e+2) n → ℂ, ∃ y : Cluster (d+2) (e+2) (j+n) → ℂ,
      (∀ i, r.p.B 0 (x i)) ∧ (∀ i, r.p.B (-(j:ℤ)) (y i)) ∧
      (∀ t, r.p.Tight 0 (mix J x t)) ∧
      ∀ t, r.p.Same n (mix J x t * f t) (mix J y t) := by
  obtain ⟨b,u,h⟩ := r.barrel hd he
  obtain ⟨g,w,g',w',wu,k⟩ := harden (by omega) rep
  obtain ⟨x,x',xw⟩ := r.filter n (h w')
  obtain ⟨y,y',yg⟩ := r.filter (j+n) (h g')
  have s : r.p.Tight (j:ℤ) (r.s^j) := by simpa using r.p.ts.pow j
  refine ⟨x, fun i => y i * (r.s^j)⁻¹, x', fun i => (y' i).lmul s.inv.down,
    fun t => (xw t).tight ((u t).mul₀ (wu t)) (by omega), fun t => ?_⟩
  have e := ((u t).down.same (k t)).trans (yg t).symm
  refine ((xw t).mul (val t)).trans ?_
  have q := (e.mulB s.inv.down).mono (show (n:ℤ) ≤ _ by omega)
  convert q using 1
  · rw [Pi.mul_apply,Pi.mul_apply,mul_comm (r.s^j) (f t)]
    simp [mul_assoc,s.ne]
  · simp [mix,Finset.sum_mul,mul_assoc]

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
