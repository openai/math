module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.CheapVia

/-!
# Repeat-then-scan in the Depot

Scan to bound rows via a bijection is itself an echo followed by
ordinary scan.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Law

open Supply Travel _root_.CategoryTheory Filter Lab Catalog
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Price.InitialAPI] [BookLaw]

theorem send_eq_id {I : Type} {U : UFrame I} {ι : Type} {L : Lab ι}
    {A : I → Lab.Venue L} {d : ℕ} {f : ∀ i, (A i).C ⟶ (A i).C}
    (h : (family U A).Stock d) (e : ∀ᶠ i in U.f, f i = 𝟙 _) :
    (family U A).bup.send (family U A).bup id f = 𝟙 _ := by
  have c : CheapVia (.id U) A A f :=
    (CheapVia.reindex h (.id _)).congr (e.mono fun _ hi => hi.symm)
  exact c.uniq (.id _) e

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I : Type} {S : Theme I} {U : UFrame I}
variable {x : Years K S}
variable {p : x.Buttons} {s : ℕ → ℕ} {F : Face}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {π : (W.bind Z).Reindex U}


lemma scan_factor (l : D.Law) {m} (a : x.Choir π p s F m)
    (b : (x.pull π).Grown (W.bind Z) (p.pull π) s F (m.pull π)) :
    D.scan x π F m =
      D.echo x π F m ≫ D.scan (W := W) (Z := Z) (x.pull π) (.id _) F (m.pull π) := by
  let c := D.crowd x π F m
  let f : ∀ i, (c.A i).C ⟶ (c.A i).C :=
    fun i => D.echo (x.pull (π.piece i)) (.id (Z i)) F (m.pull (π.piece i))
  have he : c.bup.send c.bup id f = 𝟙 _ :=
    send_eq_id (A := c.A) (a.stock l)
      (a.rows.mono fun _ h => l.replay.id h)
  calc
    _ = D.scan x π F m ≫ c.bup.send c.bup id f := by rw [he]; exact (Category.comp_id _).symm
    _ = _ := l.scanRules.spread (r := .id W) (f := fun i => .id (Z i))
      a ⟨a.ci,Function.bijective_id,b,a.rows⟩



variable {J : Type} {V : UFrame J}

lemma echo_scan_factor (l : D.Law) {m} {θ : V.Reindex U} {φ : (W.bind Z).Reindex V}
    (a : x.Grown U p s F m)
    (b : (x.pull θ).Choir φ (p.pull θ) s F (m.pull θ))
    (c : (x.pull (θ.comp φ)).Grown (W.bind Z) (p.pull (θ.comp φ)) s F (m.pull (θ.comp φ))) :
    D.echo x θ F m ≫ D.scan (x.pull θ) φ F (m.pull θ) =
      D.echo x (θ.comp φ) F m ≫ D.scan (W := W) (Z := Z)
        (x.pull (θ.comp φ)) (.id _) F (m.pull (θ.comp φ)) := by
  rw [l.scan_factor b c, ← Category.assoc]
  have e := l.replay.comp (f := θ) (g := φ) ⟨a,b.full⟩ ⟨b.full,c⟩
  exact congrArg (· ≫ D.scan (W := W) (Z := Z)
    (x.pull (θ.comp φ)) (.id _) F (m.pull (θ.comp φ))) e

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Law
