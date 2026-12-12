module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.UChart

/-!
Abbreviations for working with U for a ring (zero PD ideal, trivial log).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

lemma PDBase.basic_map (φ : A →+* B) :
    (basic A).Map (basic B) (Prelog.unitsMap φ).bundle :=
  map_of_zero _ _ rfl _

open CategoryTheory

namespace PLRingCoeffs.Chart

variable {I J : Type*} [Category* I] [Category* J] {S T V W : Sites J}
variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T} {R : PLRingCoeffs V} {X : PLRingCoeffs W}
variable (a : Chart (Prelog.units A).bundle P) (b : Chart (Prelog.units B).bundle Q)
variable {L M N K : ℕ∞} {f : T.Map S}

abbrev UB := a.valid_basic.univ

abbrev UBmap (hle : M ≤ L) (φ : A →+* B) (p : Map f P Q)
    (h : a.post p = b.pre (Prelog.unitsMap φ).bundle) :
    TrayCoeffs.Map f (a.UB L) (b.UB M) :=
  a.valid_basic.map b.valid_basic hle (PDBase.basic_map φ) p h

lemma UBmap_id :
    a.UBmap a (le_refl L) (.id _) (.id _) rfl = .id _ :=
  a.valid_basic.map_id L

lemma reindex_UBmap (hle : M ≤ L) (φ : A →+* B) (p : Map f P Q)
    (h : a.post p = b.pre (Prelog.unitsMap φ).bundle) (F : I ⥤ J) :
    (a.UBmap b hle φ p h).reindex F =
      (a.reindex F).UBmap (b.reindex F) hle φ (p.reindex F)
        (congrArg (fun x => x.reindex F) h) :=
  rfl

variable (c : Chart (Prelog.units C).bundle R)
variable {g : V.Map T} {φ : A →+* B} {ψ : B →+* C} {p : Map f P Q} {q : Map g Q R}

lemma UBmap_comp_chart
    (hq : b.post q = c.pre (Prelog.unitsMap ψ).bundle)
    (hp : a.post p = b.pre (Prelog.unitsMap φ).bundle) :
    a.post (q.comp p) = c.pre (Prelog.unitsMap (ψ.comp φ)).bundle :=
  Valid.map_comp_chart hq hp

lemma comp_UBmap
    (k : N ≤ M) (hq : b.post q = c.pre (Prelog.unitsMap ψ).bundle)
    (l : M ≤ L) (hp : a.post p = b.pre (Prelog.unitsMap φ).bundle) :
    (b.UBmap c k ψ q hq).comp (a.UBmap b l φ p hp) =
      a.UBmap c (k.trans l) (ψ.comp φ) (q.comp p) (UBmap_comp_chart a b c hq hp) :=
  Valid.comp_map ..

variable {a b c}

lemma UBmap_arrow_congr {f' : T.Map S}
    {φ' : A →+* B} {p' : Map f' P Q} {k : M ≤ L}
    {h : a.post p = b.pre (Prelog.unitsMap φ).bundle}
    {h' : a.post p' = b.pre (Prelog.unitsMap φ').bundle}
    (e : φ = φ') (ep : p.arrow = p'.arrow) :
    (a.UBmap b k φ p h).arrow = (a.UBmap b k φ' p' h').arrow :=
  Valid.map_arrow_congr (by subst φ'; rfl) ep

lemma UBmap_arrow_square
    {d : Chart (Prelog.units D).bundle X}
    {f' : W.Map S} {g' : V.Map W} {p' : Map f' P X} {q' : Map g' X R}
    {φ' : A →+* D} {ψ' : D →+* C}
    {k : N ≤ M} {l : M ≤ L} {k' : N ≤ K} {l' : K ≤ L}
    {hp : a.post p = b.pre (Prelog.unitsMap φ).bundle}
    {hq : b.post q = c.pre (Prelog.unitsMap ψ).bundle}
    {hp' : a.post p' = d.pre (Prelog.unitsMap φ').bundle}
    {hq' : d.post q' = c.pre (Prelog.unitsMap ψ').bundle}
    (e : ψ.comp φ = ψ'.comp φ')
    (ep : q.arrow.comp p.arrow = q'.arrow.comp p'.arrow) :
    (b.UBmap c k ψ q hq).arrow.comp (a.UBmap b l φ p hp).arrow =
      (d.UBmap c k' ψ' q' hq').arrow.comp (a.UBmap d l' φ' p' hp').arrow := by
  rw [← TrayCoeffs.Map.comp_arrow, ← TrayCoeffs.Map.comp_arrow, comp_UBmap, comp_UBmap]
  exact UBmap_arrow_congr e ep

end PLRingCoeffs.Chart
end OAI.NumberTheory.Transcendence
