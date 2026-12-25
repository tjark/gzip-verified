session Gzip = AutoCorres2_Main +
  description "Verification of the compressor and decompressor of GNU Gzip: DEFLATE (RFC 1951) in the gzip file format (RFC 1952)"
  options [timeout = 3600]
  directories
    "proofs/spec"
    "proofs/unzip"
    "proofs/zip"
  theories
    Gzip_C

    Deflate_Spec
    Deflate_Spec_Test
    Deflate_Huffman
    Deflate_Encode
    Deflate_Blocks
    Deflate_Size
    Gzip_Spec
    Gzip_Encode
    Crc32_Slice

    Crc32_Table
    Crc32_Update
    Bit_Buffer
    Unzip_Bits
    Unzip_Input
    Unzip_Needbits
    Unzip_Output
    Unzip_Stack
    Unzip_Stored
    Huft_Walk
    Unzip_Huft_Decode
    Huft_Code
    Huft_Table
    Huft_Budget
    Huft_Sort
    Unzip_Huft_Sort
    Unzip_Huft_Entry
    Unzip_Huft_Tables
    Huft_Step
    Unzip_Huft_Build
    Unzip_Huft_Prologue
    Huft_Link
    Unzip_Huft_Link
    Unzip_Codes_Tables
    Unzip_Copy
    Unzip_Inflate_Decode
    Unzip_Inflate_Codes
    Unzip_Inflate_Fixed
    Unzip_Read_Lengths
    Unzip_Inflate_Dynamic
    Unzip_Inflate_Block
    Unzip_Header
    Unzip
    Huft_Total
    Huft_Safe
    Unzip_Huft_Total
    Unzip_Huft_Safe
    Unzip_Total_Decode
    Unzip_Total_Codes
    Unzip_Total_Dynamic
    Unzip_Total_Block
    Unzip_Total_Top
    Unzip_Total_Header
    Unzip_Member
    Unzip_Total

    Zip_Output
    Zip_Gen_Codes
    Zip_Ct_Init
    Zip_Compress_Block
    Huffman_Tree
    Zip_Pqdownheap
    Zip_Build_Forest
    Zip_Build_Tree
    Zip_Gen_Bitlen
    Zip_Tree_Codes
    Length_Rle
    Zip_Send_Trees
    Zip_Flush_Block
    Zip_Ct_Tally
    Zip_Rsync
    Zip_Fill_Window
    Zip_Longest_Match
    Zip_Longest_Match_Unaligned
    Zip_Deflate_Fast_Body
    Zip_Rsync_Frame
    Zip_Deflate_Fast
    Zip_Deflate_Lazy
    Zip

    Gzip_Roundtrip
    Gzip_Start
    Gzip_Returns
  document_files
    "root.bib"
    "root.tex"

session Gzip_Validation in validation = Gzip +
  description "The assumptions of the main theorems can be met, and the code runs from start to finish on a concrete input"
  options [timeout = 1800, document = false]
  theories
    Gzip_Witness
    Gzip_Run
