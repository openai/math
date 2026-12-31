module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Sampling a shoot
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}

variable {i : S.Pad U} {j : T.Pad V} {a : ℝ}

variable {R : Type} {X : UFrame R} {Jd : R → Type} {Y : ∀ r, UFrame (Jd r)}
  {π : (X.bind Y).Reindex V}

open Lab

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

lemma Years.Choir.volley [Price.InitialAPI] [BookLaw] (l : D.Law)
    {r : (W.bind Z).Reindex X} {m : T.Records}
    (ci : W.CI) (h : y.Choir π q s g m) :
    let e := π.comp (r.spreadsSample Y)
    let stack : Stack W Z X (orth g) := ⟨r, (D.crowd y π g m).A⟩
    Function.Bijective e →
    (∀ᶠ h in W.f, (y.pull (e.piece h)).Choir (W := Z h) (Z := fun j => Y (r ⟨h,j⟩))
      (.id _) (q.pull (e.piece h)) s g (m.pull (e.piece h))) →
    Slab W (D.crowd y e g m).A stack.nested.A
      (D.scan y π g m) (D.scan y e g m) stack.split
      (fun h => D.scan (y.pull (e.piece h)) (.id _) g (m.pull (e.piece h))) := by
  intro e stack bij rows
  have he : y.Choir e q s g m := ⟨ci,bij,h.full,rows.mono fun _ t => t.full⟩
  refine ⟨?_,(l.hear.nested h he (rows.mono fun _ t => t.ci)).w.symm⟩
  have stock : stack.nested.Stock (g.light s) :=
    ⟨ci,inferInstance,rows.mono fun _ t =>
      ⟨inferInstanceAs (Finite ↥g), (t.stock l).inPrint.bench,
        (Route.enters_id _).toSafe,one_pos⟩⟩
  exact (Window.id ..).cheap (he.stock l) stock tendsto_const_nhds
    (rows.mono fun _ t => l.scanRules.passport t)

namespace Shift.Fires

variable {I' : L → Type} {U' : ∀ h, UFrame (I' h)}
  {f : (W.bind U').Reindex U} {t : ∀ h, Tempo (U' h)}
  {r : (W.bind Z).Reindex X}

lemma pieces [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] (l : D.Law)
    (h : k.Fires p q s B π g F i j a)
    {cost : L → ℝ} (ci : W.CI) (bij₀ : Function.Bijective f) (pos : PosRate W cost)
    (si : ∀ᶠ h in W.f, i.tempo.Sync (f.piece h) (t h)) :
    let V' := fun h => (Z h).bind (fun j => Y (r ⟨h,j⟩))
    let e : (W.bind V').Reindex V := π.comp (r.spreadsSample Y)
    let stack : Stack W Z X (orth g) := ⟨r,(D.crowd y π g j.data).A⟩
    Function.Bijective e →
    ∀ {v : ∀ h, Tempo (V' h)} {b' : ∀ h, (U' h).Branch (V' h)}
      {k' : ∀ h, Shift (x.pull (f.piece h)) (b' h) (y.pull (e.piece h))},
    (∀ᶠ h in W.f, j.tempo.Sync (e.piece h) (v h)) →
    (∀ᶠ h in W.f, k.Feeds (f.piece h) (e.piece h) (k' h)) →
    (∀ᶠ h in W.f, (k' h).Fires (p.pull (f.piece h)) (q.pull (e.piece h)) s
      (B.pull (e.piece h)) (.id _) g F (i.piece (f.piece h) (t h))
      (j.piece (e.piece h) (v h)) (cost h)) →
    Slab W (D.crowd x f g i.data).A stack.nested.A (D.sendOff k B π g F i j)
      (D.scan x f g i.data) stack.split
      (fun h => D.sendOff (k' h) (B.pull (e.piece h)) (.id _) g F
        (i.piece (f.piece h) (t h)) (j.piece (e.piece h) (v h))) := by
  intro _ _ _ bij v b' k' sj feed rows
  exact (h.delivers.pieces l ci bij₀ bij feed si sj pos (rows.mono fun _ t => t.delivers)).comp
    (h.choir.volley l ci bij (rows.mono fun _ t => t.choir))

end Shift.Fires
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
