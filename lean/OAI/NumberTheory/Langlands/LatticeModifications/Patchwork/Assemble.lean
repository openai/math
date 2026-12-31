module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Embroidery
import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount.Fabric
import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount.Dress
public import OAI.NumberTheory.Langlands.LatticeModifications.Matins

/-!
# Assemble the route
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork


open Filter Supply Vacuum Easel Dust PIT Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I}

namespace Mount
variable {p : Mount U} {x : Years K T} {m n : T.Records}
  {r : I → RateCard} {w : Fibres x} {vol : (Col → ℝ) → ℝ}
  {d : Deck U} {k : T.Records}
  (s : p.Stitch x m n r w vol)

variable [Serre.Available.{0}] [SiestaLaw]

private lemma leg {a : Card U} {l}
    (a' : p.Edge x m n r w vol {a} k)
    (b : p.Edge x m n r w vol d l) (h : a ∈ d) :
    p.Leg (p.sew x m w).y k l := by
  have aug := a'.seam.aug b.seam (Finset.singleton_subset_iff.mpr h)
  obtain ⟨c,e⟩ := SiestaLaw.saleIso a'.short_day b.short_day aug h
    (fun _ g => (p.priority (b.seam.sub g) (b.seam.sub h)).1) .direct
  exact ⟨aug,c,e⟩

namespace Stitch
variable [PaintLaw] [MatinsLaw]
include s

private lemma find (u : d ⊆ p.all) (v : d.Nonempty) (can : p.scheme.Can d) :
    ∃ k, p.Edge x m n r w vol d k := by
  obtain ⟨k,a⟩ := s.valid.seam (n := n) (p.scale r)
    (s.records.mono fun _ t => ⟨t.2.1,t.2.2.2.1⟩) u v
  exact ⟨k,s.edge a can⟩

lemma route : ∃ z : p.Route x m, Weal z n r w vol := by
  have a := s.edge s.seam (p.can_ab (Finset.singleton_subset_iff.mpr p.a_ab))
  obtain ⟨ab,h⟩ := s.find p.sub_ab ⟨_,p.a_ab⟩ (p.can_ab (Finset.Subset.refl _))
  obtain ⟨bc,i⟩ := s.find p.sub_bc ⟨_,p.b_bc⟩ (p.can_bc (Finset.Subset.refl _))
  have u := Finset.singleton_subset_iff.mpr p.b_bc
  have v := Finset.singleton_subset_iff.mpr p.c_bc
  obtain ⟨mid,b⟩ := s.find (u.trans p.sub_bc) (Finset.singleton_nonempty _) (p.can_bc u)
  obtain ⟨dst,c⟩ := s.find (v.trans p.sub_bc) (Finset.singleton_nonempty _) (p.can_bc v)
  exact ⟨⟨_,_,mid,dst,ab,bc,(p.sew x m w).same U p.F,
    leg a h p.a_ab,leg b h p.b_ab,leg b i p.b_bc,leg c i p.c_bc,
    a.short_day.age,b.short_day.age,c.short_day.age,h.seam.decks,i.seam.decks⟩,
    rfl,.rfl,a,h,b,i,c⟩

end Stitch
end Mount

theorem assembled [PaintLaw] [MatinsLaw] [SiestaLaw] : SewLaw where
  route s := s.route

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
