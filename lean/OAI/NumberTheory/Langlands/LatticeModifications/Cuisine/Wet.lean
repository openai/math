module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Renew
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pitch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Slice

/-!
# XP flights

The route with the XP aperture, including the closed upper face.
At fee zero a flat XP endorsement is also a bare endorsement.
Thus issuance in the paid setting can donate flights to bare bids.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply

variable {I : Type} {M : Machine I} {s : Station I} {n : ℕ}

noncomputable def wet (s : Station I) (o : Office M ℚ) (a : ℚ) : Route M :=
  route s o (XP.head s.F a) (XP.Live s.F a) id

variable {φ : Flight M n} {x : Qty}

section

variable {D ι : Type} [AddCommGroup D] {o : Office M D} {k : Heading D ι}

lemma Flight.Valid.open_all (v : φ.Valid s x) : s.Open φ.all :=
  ⟨v.setup.usage.spare.roleSpare, v.setup.usage.regular⟩

lemma Flight.Runs.endorsed {g} (runs : φ.Runs s o k x g) (v : φ.Valid s x) :
    o.endorsed s s.Open k (fare I x g) φ.q := by
  refine ⟨_, v.radii rfl rfl, v.setup.usage.toAllowed, v.open_all, _, ?_, runs⟩
  filter_upwards [v.performs] with i p a b e
  obtain ⟨h, ok⟩ := p a b e
  exact ⟨h, ok _⟩

end

variable {o : Office M ℚ} {a : ℚ}

lemma wet_admits {g} (runs : φ.Runs s o (XP.head s.F a) x g)
    (v : φ.Valid s x) : (wet s o a).admits x g φ :=
  ⟨v,runs.endorsed v⟩

lemma runs_dry (flat : XP.Flat s a o.duo) (pos : 0 < a)
    {Y : Fin n → I → Tokens} {E : Battery M}
    {f : ∀ j, Op (Y j) E}
    (h : RunsFee s s.Open o.duo (XP.head s.F a) x 0 f) :
    RunsFee s s.Open (bareOffice s.F o.toViewer).duo (bareHead s.F) x 0 f := by
  have cut (b : Idle) : (bareOffice s.F o.toViewer).duo.cut b = o.duo.cut 0 := by
    funext k
    cases k
    · exact flat.zero.symm
    · exact (flat.low 0).symm
  have seed {y} (w : s.F.White y) : o.duo.zone y 0 := by
    rw [flat.zone]
    exact XP.live_zero pos w
  constructor
  · intro y b w
    have z := h.raises y 0 (seed w)
    rw [flat.zone] at z
    exact z.white
  · intro y b w j k
    rw [cut,cut]
    simpa using h.pay (seed w) j k
  · intro y b w
    have p := h.cube y 0 (fun v => by rw [smul_zero, add_zero]; exact XP.live_zero pos (w v))
    simp only [Duplex.hi, Duplex.lo, cut]
    simpa only [smul_zero, add_zero] using p

lemma dry_admits_of_wet (flat : XP.Flat s a o.duo) (pos : 0 < a)
    (h : (wet s o a).admits x 0 φ) :
    (dry s o.toViewer).admits x 0 φ := by
  obtain ⟨v, Y, ⟨nn,app,d,p,g⟩, u, oo, f, exec, runs⟩ := h
  exact ⟨v, Y, ⟨nn,app,d,p,g⟩, u, oo, f, exec, runs_dry flat pos runs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
