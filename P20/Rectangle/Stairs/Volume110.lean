module

public import P20.Rectangle.Stairs.Apery110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def decode110 (x y a c : Int) (w : Coord110) := Word110 x y a c w.i w.j w.h w.n

theorem apCount110 {A : List Int} (hb : S.Atom b)
    (nd : A.Nodup) (ap : ∀ p, p∈A ↔ S.Ap110 b p) : A.length=b.toNat := by
  let base := (List.range b.toNat).map (fun i : Nat => (i:Int))
  let vals := A.map (fun i => i%b)
  have mb (z : Int) : z∈base ↔ 0≤z ∧ z<b := by
    simp only [base,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,g,rfl⟩;omega
    intro g
    exact ⟨z.toNat,by omega,by omega⟩
  have inc (z : Int) : z∈vals ↔ z∈base := by
    rw [mb]
    constructor
    · intro g
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp g
      exact ⟨Int.emod_nonneg _ (by have := hb.2.1;omega),Int.emod_lt_of_pos _ hb.2.1⟩
    rintro ⟨u0,v0⟩
    obtain ⟨p,r,e0⟩ := S.apResidue110 hb u0 v0
    exact List.mem_map.mpr ⟨p,(ap _).mpr r,e0⟩
  have bn : base.Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (by intro i j h0 e0;omega)
  have vn : vals.Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro p q hp hq ne eq
    have g := (ap _).mp hp
    have r := (ap _).mp hq
    have := S.apLt110 hb g r.1 (Eq.symm eq)
    have := S.apLt110 hb r g.1 eq
    omega
  have a0 := subLength base vals bn (fun z => (inc z).mpr)
  have a1 := subLength vals base vn (fun z => (inc z).mp)
  simp only [base,vals,List.length_map,List.length_range] at a0 a1
  omega

theorem divisorList110 (f : S.Mix109 a b x y c (M+1) l 0 0) (le : M≤l)
    (full : S.Full110 a b x y c (M+1) l) :
    ∃ L : List Int, L.Nodup ∧ (∀ p, p∈L ↔ S.Div110 b p) ∧
      L.length=2*stairSum110 M+(l-M)*((M+1)*(M+2)) := by
  refine ⟨(blocks110 M l).map (decode110 x y a c),?_,?_,by rw [List.length_map,blocksLen110]⟩
  · apply List.pairwise_map.mpr
    apply (blocksND110 le).imp_of_mem
    rintro ⟨i,j,h,n⟩ ⟨I,J,H,N⟩ g t ne eq
    obtain ⟨fit,sep⟩ := (blocksMem110 le).mp g
    have e0 : Word110 x y a c i j h n=Word110 x y a c I J H N := eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := S.unique110 f.toRect108 full (S.divWord110 f fit) rfl e0 sep
      ((blocksMem110 le).mp t).2
    exact ne rfl
  intro p
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨i,j,h,n⟩,g,rfl⟩
    exact S.divWord110 f ((blocksMem110 le).mp g).1
  intro h0
  obtain ⟨i,j,h,n,eq,fit,sep⟩ := S.normWord110 f full h0
  exact ⟨⟨i,j,h,n⟩,(blocksMem110 le).mpr ⟨fit,sep⟩,eq.symm⟩

theorem volume110 {L} (asym : S.AS) (comp : S.Complete L)
    (f : S.Mix109 a b x y c (M+1) l 0 0) (le : M≤l)
    (full : S.Full110 a b x y c (M+1) l) :
    b.toNat=2*stairSum110 M+(l-M)*((M+1)*(M+2))+L.length := by
  obtain ⟨A,nd,ap,len⟩ := S.divisorList110 f le full
  let g := fun p => p+b
  have count : (A++L.map g).length=b.toNat := by
    apply S.apCount110 f.hx
    · rw [List.Nodup,List.pairwise_append]
      refine ⟨nd,List.pairwise_map.mpr (comp.1.imp ?_),?_⟩
      · intro p q ne eq;unfold g at eq;omega
      intro p hp z hz eq
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      have m := ((ap _).mp hp).2
      have h := S.reflect asym ((comp.2 _).mp hq)
      unfold g at eq
      exact h.1.1 (S.via m (by omega))
    intro p
    rw [List.mem_append,ap,S.apSplit110 asym f.hx,List.mem_map]
    constructor
    · rintro (g0|⟨q,hq,eq⟩)
      · exact .inl g0
      unfold g at eq
      rw [show p-b=q by omega]
      exact .inr ((comp.2 _).mp hq)
    rintro (g0|g0)
    · exact .inl g0
    exact .inr ⟨p-b,(comp.2 _).mpr g0,by unfold g;omega⟩
  rw [List.length_append,List.length_map,len] at count
  exact count.symm
end P20.NS
