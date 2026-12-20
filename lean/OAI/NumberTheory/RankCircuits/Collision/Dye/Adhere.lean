/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Dye.Sticks

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
set_option synthInstance.maxSize 4096


theorem cancel_double
    {z : Station} {s} (hs : z.Live s) {U : (z.X s).Sub}
    {r} {x : (z.X s).El r} (h : x+x ∈ₕ U) : x ∈ₕ U := by
  let f := Hom.id (z.X s) + Hom.id _
  have one : z.Cheap 1 := by trop
  have inj : f.Injective := by
    have two : z.scalar (1+1) = 1+1 := by standardize; simp [add_smul]
    have a := z.ver_scalar_bijective hs (b := 1+1) (by rw [two]; exact one.add one)
      (by standardize; norm_num)
    rw [two,z.ver_add hs one one,z.ver_one hs] at a
    exact a.1
  have e : f.image U = U := Sub.eq_of_le_of_dim_ge
    (Hom.image_le_iff.mpr (fun _ h => by simpa [f] using U.add_mem h h))
    (inj.dim_image _).ge
  apply inj.apply_mem_image.mp
  rw [e]; simpa [f]

namespace Dye
open Igneous VF
variable {z : Archive} {P : z.main.mat}

theorem Ok.vertCheap (hp : Ok z P) : z.main.Cheap P := by
  trop only [z.main.price_le hp.ok,hp.ht]

private theorem split (z : Archive) (P) :
    dye z P + dye z P =
      (1 + Sign.sign z) + (1 + -Sign.sign z) * z.main.vert P := by
  let h := z.main.finite
  unfold Sign.sign
  standardize with h
  let := @Fintype.ofFinite _ h
  funext σ
  simp
  split <;> simp [add_mul]


variable [PlaceAPI] [SQ.Passage]

theorem Ok.sticks (hp : Ok z P) {o : Output z} (d : Dawn o)
    {s : Slot} (hs : s.Good gS) (t)
    (h : (z.main.ver s P).image ((o.Y s).cut t) ⊆ₐ[gS] (o.Y s).cut t) :
    (z.main.br s (dye z P)).image ((o.Y s).cut t) ⊆ₐ[gS] (o.Y s).cut t := by
  have live : z.main.Live s := by trop
  have a : z.main.CheapB 1 := by trop
  have b := (Sign.ok z).cheap
  have c : z.main.CheapB (z.main.vert P) := by simpa using hp.vertCheap
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  have st := Sign.sticks d hs t
  apply cancel_double live
  rw [← Hom.add_apply, ← z.main.br_add live hp.cheap hp.cheap, split,
    z.main.br_add live (a.add b) ((a.add b.neg).mul c),
    z.main.br_mul live (a.add b.neg) c,
    z.main.br_add live a b, z.main.br_add live a b.neg, z.main.br_neg live b,z.main.br_one live]
  simp only [Hom.add_apply, Hom.comp_apply, Hom.id_apply, Hom.neg_apply]
  have yp := h ((z.main.ver ..).mem_image_of_mem hy)
  exact Sub.add_mem _ (Sub.add_mem _ hy (st ((z.main.br ..).mem_image_of_mem hy)))
    (Sub.add_mem _ yp (Sub.neg_mem _ (st ((z.main.br ..).mem_image_of_mem yp))))

end Dye
end OAI.NumberTheory.RankCircuits.Collision
