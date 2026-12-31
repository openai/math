module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Stair

/-!
# Passive embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


structure Pad (L M : Type) [Lattice L] [Ranked L] [Window L]
    [Lattice M] [Ranked M] [Window M] where
  map : L → M
  sup (x y) : map (x⊔y) = map x ⊔ map y
  inf (x y) : map (x⊓y) = map x ⊓ map y
  rolls (a x) : map (roll a x) = roll a (map x)
  gaps (x y) : gap (map x) (map y) = gap x y

namespace Pad

variable {L M N : Type} [Lattice L] [Ranked L] [Window L]
  [Lattice M] [Ranked M] [Window M] [Lattice N] [Ranked N] [Window N]
  {p : Pad L M} {q : Pad M N}
  {F F' : Clip L} {G G' : Clip M} {H : Clip N}

theorem mono (p : Pad L M) : Monotone p.map :=
  fun _ _ h => gap_eq_zero.mp ((p.gaps ..).trans (gap_eq_zero.mpr h))

theorem blends (p : Pad L M) (t x y) :
    p.map (blend t x y) = blend t (p.map x) (p.map y) := by
  apply le_antisymm
  · refine (le_blend _).mpr fun _ => ?_
    rw [← p.rolls, ← p.rolls, ← p.sup]
    exact p.mono (blend_upper ..)
  · refine (blend_le _).mpr fun _ => ?_
    rw [← p.rolls, ← p.rolls, ← p.inf]
    exact p.mono (blend_lower ..)

def refl : Pad L L :=
  ⟨id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩


def trans (p : Pad L M) (q : Pad M N) : Pad L N where
  map x := q.map (p.map x)
  sup _ _ := by rw [p.sup,q.sup]
  inf _ _ := by rw [p.inf,q.inf]
  rolls _ _ := by rw [p.rolls,q.rolls]
  gaps _ _ := by rw [q.gaps,p.gaps]

structure Links (p : Pad L M) (F : Clip L) (G : Clip M) : Prop where
  img (x y) : p.map (F.img x y) = G.img (p.map x) (p.map y)
  pre (x y) : p.map (F.pre x y) = G.pre (p.map x) (p.map y)

theorem Links.one : p.Links 1 1 := ⟨p.sup,p.inf⟩

theorem Links.refl : Pad.refl.Links F F := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Links.trans (h : p.Links F G) (k : q.Links G H) : (p.trans q).Links F H where
  img _ _ := (congrArg q.map (h.img ..)).trans (k.img ..)
  pre _ _ := (congrArg q.map (h.pre ..)).trans (k.pre ..)

theorem Links.mul (h : p.Links F G) (k : p.Links F' G') : p.Links (F*F') (G*G') where
  img _ _ := by rw [Clip.mul_img,Clip.mul_img,h.img,k.img]
  pre _ _ := by rw [Clip.mul_pre,Clip.mul_pre,k.pre,h.pre]

theorem Links.pay (h : p.Links F G) (x c) : G.pay (p.map x) c = F.pay x c := by
  rw [Clip.pay,Clip.pay,← p.rolls, ← h.img,p.gaps]

end Pad


namespace Stair

variable {A B C : Ground} {s : Stair A B C} {a : ℕ → ℝ}

private theorem shifts (h : Monotone a) (x : Flag A) :
    Antitone (fun i => roll (-a i) x) :=
  fun _ _ k => roll_mono (neg_le_neg (h k)) _

/-- Extra costs on passive shelves. -/
def pad (s : Stair A B C) (a : ℕ → ℝ) (h : Monotone a) : Pad (Flag A) (Flag C) where
  map x := s.assemble (fun i => roll (-a i) x)
  sup _ _ := by rw [← assemble_sup]; simp_rw [map_sup]
  inf x y := by rw [← assemble_inf s (shifts h x) (shifts h y)]; simp_rw [map_inf]
  rolls _ _ := by rw [← assemble_roll]; simp [add_comm]
  gaps x y := by
    rw [s.assemble_gap (shifts h x) (shifts h y)]
    simp only [gap_roll, ← Finset.sum_mul, s.weight_total, one_mul]

theorem Link.links {F : RMap A.L} {G : RMap C.L} (k : s.Link F G) (h : Monotone a) :
    (s.pad a h).Links (A.clip F) (C.clip G) where
  img x y := by
    simp only [pad]
    rw [k.assemble_img (shifts h x)]
    simp_rw [(A.stationary F).img_roll]
  pre x y := by
    simp only [pad]
    rw [k.assemble_pre (shifts h x) (shifts h y)]
    simp_rw [(A.stationary F).pre_roll]

end Stair

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
