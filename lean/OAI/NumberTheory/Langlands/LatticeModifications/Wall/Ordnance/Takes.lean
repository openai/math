module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer.Carry.CarryBag
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Width

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace Ordnance.Offer.Carry

variable {ι : Type*} {l : Filter ι}
    {a : (A.usingLabels B.D).ChartBook σ} {b : B.ChartBook τ}
    {u : (A.usingLabels B.D).Offer σ} {v : B.Offer τ}
    {f : Chord (A.usingLabels B.D) σ B τ} {s : ℤ} {p : B.D.CoinProbe → Prop}

lemma takes (e : Carry A u v f s p) (ep : ∀ᶠ x in B.D.fine, p x)
    (ga : a.Scaffold) (gb : b.Scaffold)
    (hu : u.Valid a) (hv : v.Valid b)
    (eu : AfterFine B.D u.CanTest) (ev : AfterFine B.D v.CanTest)
    {t : Tour l a} {r : Tour l b}
    (h : t.To r f) (z) :
    t.take (u.fare a z) = r.take (v.fare b z) := by
  obtain ⟨P,c,k,rfl⟩ := (show AfterFine B.D (fun V d =>
    p ⟨V,d⟩ ∧ u.CanTest V d ∧ v.CanTest V d) from
    ⟨eu.valid,eu.portrait,ep.and (eu.event.and ev.event)⟩).batch z
  let K := u.sectors ∪ v.sectors.image (· - s)
  have m : u.Menu P K (s-s) :=
    ⟨fun i => (k i).2.1,by simp [K]⟩
  have n : v.Menu P K s :=
    ⟨fun i => (k i).2.2,fun δ hd => Finset.mem_image.mpr
      ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd),sub_add_cancel ..⟩⟩

  rw [m.printed_germ hu ga eu, n.printed_germ hv gb ev]
  apply Germ.coe_eq.mpr
  filter_upwards [h,t.high.eventually (m.bring_printed hu ga (f := f) (d := b)),
    (ChartBook.high.comp r.high).eventually (n.serves hv gb)] with i d j hn
  change _ = v.printed b _ _ _ _ (r.spot i)
  obtain ⟨w⟩ := hn (r.spot i).active
  exact (j _ d (e.serve (fun i => (k i).1) w) c).trans
    ((e.samePlate _ w _ _).trans (n.see hv w _ _).symm)

end Ordnance.Offer.Carry

namespace Ordnance.Edition.Into
variable [PlateauAPI R]
    {d : Dial S σ} {E : A.Edition τ} {g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {u : A.Offer σ} {v : A.Offer τ}
    {s : ℤ} {p : A.D.CoinProbe → Prop}

lemma enlarges (w : (A.chamber d).Into E g) (b : A.Body) (hd : d.Valid)
    (e : Offer.Carry A u v (.plain _ g) s p) (ep : ∀ᶠ x in A.D.fine, p x)
    (ga : (A.alcove d).Scaffold) (gb : E.chart.Scaffold)
    (hu : u.Valid (A.alcove d)) (hv : v.Valid E.chart)
    (eu : AfterFine A.D u.CanTest) (ev : AfterFine A.D v.CanTest)
    (z) :
    w.enlarge b hd (u.fare (A.alcove d) z) = v.fare E.chart z := by
  rw [← Tour.id_take (v.fare _ z)]
  exact e.takes ep ga gb hu hv eu ev (w.trimTour_to b hd _) z

end Ordnance.Edition.Into
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
