module
public import OAI.NumberTheory.RankCircuits.Crystal.Dictionary
public import OAI.NumberTheory.RankCircuits.Crystal.Pull

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
open Multiset

namespace Sheet
variable {s : Sheet} {A B : s.Basket} {a b : s.Pole} {f g : s.G → ℂ}

open Series

def center (a : s.Pole) : Series s.p s.G ℕ where
  At d := Mild (replicate d a)
  valid h := Mild.bd h
  inflate h le := h.inflate ((replicate_le_replicate _).mpr le)
  addAt := Mild.add
  mulAt := by intros; rw [replicate_add]; apply Mild.mul <;> assumption
  constAt := mild_const

def bead (s : Sheet) (a : s.Pole) := s.p.s • s.η a
theorem bead_low [Clean s] (a : s.Pole) (t) : s.p.B 1 (s.bead a t) :=
  s.p.ts.down.rmul (Clean.eta a t)

/-- Center-pole series extended by weighted ζ. -/
def crystal [Clean s] (a : s.Pole) : Series s.p s.G ℕ :=
  (center a).adjoin (s.bead a) (fun t => (bead_low _ t).mono (by decide))

variable {d e : ℕ} {z w : Z}

/-- Integral sampled sections. -/
structure Sample (s : Sheet) (d : ℤ) (z : Z) (f : s.G → ℂ) : Prop where
  bd : ∀ t, s.p.B 0 (f t)
  sec : ∃ F, s.T.Sec d z F ∧ ∀ t, F t.val.up = f t

theorem Sample.mul {d e} (hf : s.Sample d z f) (hg : s.Sample e w g) :
    s.Sample (d+e) (z+w) (f*g) :=
  let ⟨_,h,v⟩ := hf.sec
  let ⟨_,k,t⟩ := hg.sec
  ⟨fun x => (hf.bd x).lmul (hg.bd x), _, h.mul k, fun x => by rw [v,t]; rfl⟩

/-- Availability of fill sections of arbitrary label. -/
class Full (s : Sheet) : Prop where
  fill : ∀ {d : ℤ}, 2 ≤ d → ∀ z, ∃ f, s.Sample d z f ∧ ∀ t, s.p.Tight 0 (f t)

variable [Clean s]

theorem sample_center {d : ℤ} [Full s] (A : s.Basket)
    (hd : d+2 ≤ card A) (z) :
    ∃ k : s.G → ℂ, (∀ t, s.p.Tight 0 (k t)) ∧
      ∀ {f}, s.Sample d z f → Mild A (k*f) := by
  obtain ⟨g,h,u⟩ := Full.fill (s:=s) (d:=(card A : ℤ)-d) (by omega) (label A-z)
  let k : s.G → ℂ := fun t => g t / den A t.val.up
  have unit (t) : s.p.Tight 0 (k t) := (u t).div (den_grid ..)
  refine ⟨_,unit,fun {f} hf => ?_⟩
  obtain ⟨F,hF,v⟩ := (h.mul hf).sec
  rw [sub_add_cancel,sub_add_cancel] at hF
  exact ⟨⟨_,hF,fun t => by
    rw [v]; simp only [Pi.mul_apply,k]
    rw [mul_right_comm (_/_),div_mul_cancel₀ _ (den_grid _ _).ne]⟩,
    fun t => (unit t).down.lmul (hf.bd t)⟩

theorem sample_ratio {d : ℤ} [Full s] {f g : s.G → ℂ}
    (hg : s.Sample d z g) (unit : ∀ t, s.p.Tight 0 (g t)) (hf : s.Sample d z (g*f))
    (hd : d+2 ≤ e) :
    (center a).Fr e f := by
  obtain ⟨k,u,h⟩ := sample_center (d:=d) (replicate e a) (by simpa) z
  exact ⟨k*g,fun t => (u t).mul₀ (unit t),h hg, by rw [mul_assoc]; exact h hf⟩

theorem shift_basket [Full s] (A B : s.Basket) (le : card A + 2 ≤ card B) :
    ∃ k : s.G → ℂ, (∀ t, s.p.Tight 0 (k t)) ∧
      ∀ {f}, Mild A f → Mild B (k*f) := by
  obtain ⟨u,v,h⟩ := sample_center (d:=card A) B (by omega) (label A)
  let den' : s.G → ℂ := fun t => den A t.val.up
  refine ⟨u*den', fun t => (v t).mul₀ (den_grid _ _), fun {f} hf => ?_⟩
  rw [mul_assoc,mul_comm den']
  obtain ⟨_,hc⟩ := hf.mer
  exact h ⟨fun t => (hf.bd t).lmul (den_grid _ _).down,_,hc.sec,hc.eq⟩

theorem Mild.center [Full s] (hf : Mild A f) (le : card A + 2 ≤ d) :
    (Sheet.center a).Fr d f := by
  obtain ⟨u,v,h⟩ := shift_basket A (replicate d a) (by simpa)
  exact ⟨_,v, mul_one u ▸ h mild_one,h hf⟩

theorem center_pull_crystal : (center a).Pull d id (crystal a) d := pull_adjoin

theorem Approx.crystal [Full s] {n} (hf : Approx n A f) (le : card A + 2 ≤ d) :
    ((Sheet.crystal a).soft n).Fr d f :=
  let ⟨_,h,v⟩ := hf
  ((h.center le).pull center_pull_crystal).soft.near v

theorem bead_at : (crystal a).At d (s.bead a) := adjoin_self

variable {X D : Type*}
variable [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
variable {S : Series s.p X D} {u v : D} {k : X → s.G}

/-- Amplification at a center: use a denominator uniform in x powers. -/
theorem center_pull {f'}
    (hd : d < s.M^2)
    (hx : ∀ i ≤ d/2, S.Pack u f' ((s.X a ∘ k)^i))
    (hy : S.Fr v (s.Y a ∘ k)) :
    (center a).Pull d k S (u+v) := by
  obtain ⟨_,y⟩ := hy
  refine ⟨_,fun {f} h => (Mild.word_hull h hd).pack_pull k
    ((hx 0 (by omega)).mul y).one ?_⟩
  rintro _ ⟨i,j,ij,jb,rfl⟩
  have z := Pack.pow_of_le y jb
  rw [one_smul,pow_one] at z
  exact (hx i (by omega)).mul z

theorem center_pull_coarse
    (hd : d < s.M^2)
    (hx : S.Fr u (s.X a ∘ k))
    (hy : S.Fr v (s.Y a ∘ k)) :
    (center a).Pull d k S (d • u + v) := by
  obtain ⟨_,h⟩ := hx
  exact center_pull hd (fun i hi => Pack.pow_of_le h (by omega)) hy

theorem center_pull_sharp {n} {w : D}
    (hd : d < s.M^2)
    (hx : (S.soft n).Fr u (s.X a ∘ k))
    (hy : (S.soft n).Fr v (s.Y a ∘ k))
    (sharp : (S.soft 1).Fr (w+w) (s.X a ∘ k)) :
    (center a).Pull d k (S.soft n) (d • w + (n • (u+(w+w)) + v)) := by
  obtain ⟨_,h⟩ := column hx sharp (d/2)
  refine (center_pull hd h hy).inflate ?_
  rw [add_assoc,smul_add,← add_smul]
  exact add_le_add (nsmul_le_nsmul_left zero_le (by omega)) le_rfl

theorem crystal_pull {n}
    (h : (center a).Pull d k (S.soft n) u)
    (hv : (S.soft n).Fr v (s.bead a ∘ k)) :
    ((crystal a).soft n).Pull d k (S.soft n) (u + n • v) :=
  (h.adjoin (bead_low _) hv).soft_in

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
