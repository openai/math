module
public import OAI.NumberTheory.RankCircuits.EC.Residue
public import OAI.NumberTheory.RankCircuits.EC.Good
public import OAI.NumberTheory.RankCircuits.EC.Standard
public import OAI.NumberTheory.RankCircuits.EC.Disk

/-!
# Good reduction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {p : Nat.Primes} {e : ℂ ≃+* Cp p}

lemma On.red {a b x y x' y'} (h : On a b x y) (hx : Red e x x') (hy : Red e y y') :
    On a b x' y' :=
  (hy.pow _).transfer (((hx.pow _).add ((Red.int _ _).mul hx)).add (Red.int ..)) h

lemma Chord.red {a x y u v X Y m x' y' u' v' X' Y' m'} (h : Chord a x y u v X Y m)
    (hx : Red e x x') (hy : Red e y y') (hu : Red e u u') (hv : Red e v v')
    (hX : Red e X X') (hY : Red e Y Y') (hm : Red e m m') :
    Chord a x' y' u' v' X' Y' m' where
  slope := (hm.mul (hx.sub hu)).transfer (hy.sub hv) h.slope
  dual := (hm.mul (hy.add hv)).transfer
    ((((hx.pow _).add (hx.mul hu)).add (hu.pow _)).add (Red.int ..)) h.dual
  sum := hX.transfer (((hm.pow _).sub hx).sub hu) h.sum
  last := hY.transfer ((hm.mul (hx.sub hX)).sub hy) h.last

namespace Model

def Fiber (E : Model) (p) := Points E.a E.b (RF p)

open Classical in
instance (E : Model) : AddCommGroup (E.Fiber p) :=
  inferInstanceAs (AddCommGroup (Points E.a E.b (RF p)))

namespace Good

variable {E : Model} (h : E.Good p) (e : ℂ ≃+* Cp p)

open Classical in
def fiber : Curve E.a E.b (RF p) (E.Fiber p) := standard.curve (h.smooth _)

local notation "d" => Model.rho E (World.fin e)

lemma exists_reduce :
    ∃ f : Pt →+ E.Fiber p,
      (∀ P, f P ≠ 0 ↔ d P = 1) ∧
      (∀ P, d P = 1 →
        Red e (E.T.x P) (h.fiber.x (f P)) ∧ Red e (E.T.y P) (h.fiber.y (f P))) := by
  have ne {P} (hp : d P = 1) : P ≠ 0 := by mist only [hp]
  have ex (P) :
      ∃ R, (R ≠ 0 ↔ d P = 1) ∧ (d P = 1 →
        Red e (E.T.x P) (h.fiber.x R) ∧ Red e (E.T.y P) (h.fiber.y R)) := by
    by_cases hp : d P = 1
    · obtain ⟨x,hx⟩ := Red.of_int e (E.xy_int _ hp).1
      obtain ⟨y,hy⟩ := Red.of_int e (E.xy_int _ hp).2
      exact ⟨h.fiber.mkPt ((E.on (ne hp)).red hx hy), by simp [hp], by simp [hx,hy]⟩
    · exact ⟨0,by simp [hp]⟩
  choose f nz red using ex
  have z {P} (hp : d P ≠ 1) : f P = 0 := not_not.mp ((nz P).not.mpr hp)
  have nn {P} (hp : d P = 1) := (nz P).mpr hp

  have close {P Q} (c : d (P-Q) ≠ 1) : f P = f Q := by
    by_cases hp : d P = 1
    · have hq : d Q = 1 := by mist only [c,hp]
      have ct : d (P-Q) < 1 := by mist only [c]
      obtain ⟨xp,yp⟩ := red P hp
      obtain ⟨xq,yq⟩ := red Q hq
      obtain ⟨dx,dy⟩ := E.xy_dist _ hp hq
      exact h.fiber.inj (nn hp) (nn hq)
        ((xp.eq_iff xq).mpr (dx.trans_lt ct)) ((yp.eq_iff yq).mpr (dy.trans_lt ct))
    · rw [z hp,z (by mist only [c,hp])]
  have neg {P} (hp : d P = 1) : f (-P) = -f P := by
    have hq : d (-P) = 1 := by simpa
    obtain ⟨xp,yp⟩ := red P hp
    obtain ⟨xq,yq⟩ := red _ hq
    rw [Theta.x_neg] at xq
    rw [Theta.y_neg] at yq
    exact h.fiber.inj (nn hq) (neg_ne_zero.mpr (nn hp))
      (by rw [Curve.x_neg]; exact xq.unique xp) (by rw [Curve.y_neg]; exact yq.unique yp.neg)
  refine ⟨⟨⟨f,z (by simp)⟩,?_⟩,nz,red⟩
  intro P Q
  change f (P+Q) = f P + f Q
  rcases ne_or_eq (d P) 1 with hp|hp
  · rw [z hp,zero_add]
    exact close (by simpa)

  rcases ne_or_eq (d Q) 1 with hq|hq
  · rw [z hq,add_zero]
    exact close (by simpa)
  rcases ne_or_eq (d (P+Q)) 1 with hr|hr
  · rw [z hr,close (P := P) (Q := -Q) (by simpa),neg hq,neg_add_cancel]
  obtain ⟨m,hm⟩ := Red.of_int e (x := E.T.slope P Q)
    (by mist only [hr,E.slope_exact _ hp hq (ne hr)])
  obtain ⟨xp,yp⟩ := red P hp
  obtain ⟨xq,yq⟩ := red Q hq
  obtain ⟨xr,yr⟩ := red _ hr
  have c := (E.chord (ne hp) (ne hq) (ne hr)).red xp yp xq yq xr yr hm
  obtain ⟨n,x,y⟩ := h.fiber.add_of_chord (nn hp) (nn hq) c
  exact (h.fiber.inj n (nn hr) x y).symm

def reduce : Pt →+ E.Fiber p := (h.exists_reduce e).choose

lemma reduce_ne (P) : h.reduce e P ≠ 0 ↔ d P = 1 :=
  (h.exists_reduce e).choose_spec.1 P

lemma reduce_zero (P) : h.reduce e P = 0 ↔ d P < 1 :=
  not_iff_not.mp ((h.reduce_ne e P).trans (by mist only))

lemma reduce_eq (P Q) : h.reduce e P = h.reduce e Q ↔ d (P-Q) < 1 := by
  rw [←reduce_zero h, map_sub, sub_eq_zero]

lemma red_x {P} (hp : d P = 1) :
    Red e (E.T.x P) (h.fiber.x (h.reduce e P)) := ((h.exists_reduce e).choose_spec.2 P hp).1

lemma red_y {P} (hp : d P = 1) :
    Red e (E.T.y P) (h.fiber.y (h.reduce e P)) := ((h.exists_reduce e).choose_spec.2 P hp).2

lemma reduce_surj : Function.Surjective (h.reduce e) := by
  intro R
  rcases eq_or_ne R 0 with rfl|ne
  · exact ⟨0,map_zero _⟩
  obtain ⟨x,hx⟩ := Red.surj e (h.fiber.x R)
  obtain ⟨P,np,px⟩ := E.T.x_surj x
  subst x
  have hp := (E.rho_eq_one ..).mpr ⟨np,hx.bound⟩
  rcases (h.fiber.x_eq_iff ((h.reduce_ne e P).mpr hp) ne).mp ((h.red_x e hp).unique hx) with eq|eq
  · exact ⟨P,eq⟩
  · exact ⟨-P,by rw [map_neg,eq,neg_neg]⟩

end Good
end Model
end OAI.NumberTheory.RankCircuits.EC
